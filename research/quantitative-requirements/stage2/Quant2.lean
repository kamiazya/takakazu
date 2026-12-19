import Evidentc.Backend.Capability
import Evident.Verification.Assurance

/-!
# Quantitative requirements, stage 2: a guaranteed quantity against a required one

A research prototype, compiled on its own (`lake env lean Quant2.lean` from the repository
root). It defines no public API and changes none.

It compares a guarantee with a requirement from data alone (`satisfies`). The comparison is
sound against a meaning when the evidence is not sampled (`satisfies_sound`); it is not sound
for sampled evidence that a requirement accepts (`sampled_accepted_unsound`), and it is not
complete (it attempts no conversion between measures, and `Interval.sub` is incomplete on
empty ranges). Both carry a measure, a bound, a subject, an input range and assumptions; the
guarantee carries its evidence kind (`Kind`: proof, exhaustive run, sampled run) and the
requirement the kinds it accepts.

Overlap with `Evident.Verification.Assurance`, which already has a status order (`Status`,
where stronger evidence meets a weaker requirement), requirements with a subject and a domain,
and requirements with allowed assumptions (`checkAllowing`). This file does not use those
requirements: it keeps a flat list of accepted kinds (section "Kinds and the assurance
order") and a one-variable `Interval` instead of a `Domain`. Refutation (a `refuted` record)
is out of scope here.

Reused, not redefined:

* `Evidentc.Backend.Relation.accepts` (`exact`, `boundedUlps n`), `F32.isNaN`, `F32.key`,
  `F32.ulpDist`, `F32.isFinite` and their lemmas: the two bit-level measures `bits` and
  `steps` ARE these relations.
* `Evident.Numerics.Binary32.signedUnits`, `expField`, `fracField`: the value of a finite
  pattern, in units of `2^-149`, for the two value measures `absolute` and `relative`.
* `Evident.Verification.Assurance.Interval` with `Interval.sub` and `Interval.sub_sound`: the
  input range (one integer variable).

Restrictions: one input variable; the exact value of a subject is an integer number of units
of `2^-149` (a dyadic rational on the subnormal grid), so an exact value such as `1/3`, an exact
infinity or an undefined exact value is not expressible; bounds are natural numbers.
-/

namespace Quant2

open Evidentc.Backend (Relation)
open Evidentc.Backend.F32 (isNaN key ulpDist isFinite)
open Evident.Verification.Assurance (Interval)

/-! ## Values and measures -/

/-- The value of a pattern in units of `2^-149` (meaningful for finite patterns). -/
def val (w : UInt32) : Int := Evident.Numerics.Binary32.signedUnits w.toBitVec

/-- The denominator of a relative bound: a bound `b` means `b · 2^-24`. -/
def relDen : Nat := 2 ^ 24

/-- What a bound measures. Two measures are never compared with each other implicitly. -/
inductive Measure where
  /-- The observed pattern is the expected pattern (`Relation.exact`); the bound is not read. -/
  | bits
  /-- Steps between the expected and the observed pattern on the ordered line of binary32
  (`Relation.boundedUlps`); rejects every NaN, accepts infinities as points. -/
  | steps
  /-- `|value(observed) - exact|` in units of `2^-149`; a result that is not finite is
  rejected. -/
  | absolute
  /-- `|value(observed) - exact| · 2^24 ≤ bound · |exact|`; a result that is not finite is
  rejected. -/
  | relative
  deriving DecidableEq, Repr

/-- The environment of a run or a use: which named assumptions hold. -/
abbrev Env := String → Bool

/-- What a subject label denotes: the expected pattern (for the bit-level measures), the exact
value (for the value measures), and the implementation, which may depend on the environment. -/
structure Sem where
  expected : Int → UInt32
  exact : Int → Int
  impl : Env → Int → UInt32

/-- The interpretation of subject labels. -/
abbrev Interp := String → Sem

/-- The bound `b` of measure `m` holds at input `x` in environment `env`. -/
def within (s : Sem) (env : Env) : Measure → Nat → Int → Bool
  | .bits, _, x => Relation.exact.accepts (s.expected x) (s.impl env x)
  | .steps, b, x => (Relation.boundedUlps b).accepts (s.expected x) (s.impl env x)
  | .absolute, b, x =>
      isFinite (s.impl env x) && decide ((val (s.impl env x) - s.exact x).natAbs ≤ b)
  | .relative, b, x =>
      isFinite (s.impl env x) &&
        decide ((val (s.impl env x) - s.exact x).natAbs * relDen ≤ b * (s.exact x).natAbs)

/-- **Item 1.** Every measure is monotone in its bound. -/
theorem within_mono {s : Sem} {env : Env} {m : Measure} {b b' : Nat} (hb : b ≤ b') {x : Int}
    (h : within s env m b x = true) : within s env m b' x = true := by
  cases m <;> simp only [within, Relation.accepts, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  · exact h
  · exact ⟨h.1, Nat.le_trans h.2 hb⟩
  · exact ⟨h.1, Nat.le_trans h.2 hb⟩
  · exact ⟨h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hb)⟩

/-! ## Guarantees, requirements and evidence kinds -/

/-- How a guarantee is known. -/
inductive Kind where
  /-- A proof about the subject's meaning. -/
  | proof
  /-- A run on every input of the range, in one environment, together with the premise that
  the implementation does not depend on the environment beyond the assumptions (`hsame` of
  `Evidence.exhaustive`), which no run observes. A "run" here is evaluation of the model's
  `impl` (by the kernel, through `decide`), not an execution of generated code. -/
  | exhaustive
  /-- A run on some inputs of the range, in one environment: a measured maximum. -/
  | sampled
  deriving DecidableEq, Repr

/-- The input points of an interval, in order. -/
def points (i : Interval) : List Int :=
  (List.range (i.hi - i.lo + 1).toNat).map fun (n : Nat) => i.lo + (n : Int)

theorem mem_points {i : Interval} {x : Int} (h : i.Mem x) : x ∈ points i := by
  obtain ⟨h1, h2⟩ := h
  simp only [points, List.mem_map, List.mem_range]
  exact ⟨(x - i.lo).toNat, by omega, by omega⟩

/-- A guaranteed quantity, without its evidence. -/
structure Spec where
  measure : Measure
  bound : Nat
  subject : String
  range : Interval
  /-- The named assumptions the guarantee rests on. -/
  assumptions : List String
  deriving DecidableEq, Repr

/-- The meaning of a spec: in every environment where its assumptions hold, the bound holds on
every input of the range. -/
def Spec.Holds (I : Interp) (s : Spec) : Prop :=
  ∀ env : Env, (∀ a ∈ s.assumptions, env a = true) →
    ∀ x, s.range.Mem x → within (I s.subject) env s.measure s.bound x = true

/-- The evidence for a spec, indexed by its kind. Only `proof` and `exhaustive` carry what
`Spec.Holds` needs; `sampled` carries a check on its points only. -/
inductive Evidence (I : Interp) (s : Spec) : Kind → Type where
  | proof (h : s.Holds I) : Evidence I s .proof
  /-- A run in `env` over every point of the range, together with the premise that the
  implementation behaves in every environment its assumptions admit as it did in `env`. That
  premise is not a fact the run observes. -/
  | exhaustive (env : Env)
      (hsame : ∀ env', (∀ a ∈ s.assumptions, env' a = true) →
        ∀ x, (I s.subject).impl env' x = (I s.subject).impl env x)
      (h : (points s.range).all (within (I s.subject) env s.measure s.bound) = true) :
      Evidence I s .exhaustive
  /-- A run in `env` over the points `pts` of the range. It records no count and no coverage:
  `pts` may be empty (`emptySampled`). `hin` (the points lie in the range) is well-formedness
  only; no theorem uses it. -/
  | sampled (env : Env) (pts : List Int) (hin : ∀ x ∈ pts, s.range.Mem x)
      (h : pts.all (within (I s.subject) env s.measure s.bound) = true) :
      Evidence I s .sampled

/-- **Item 8, the exhaustive rule.** A run over every point of a finite range gives the bound
on the range, given the premise `hsame`. -/
theorem exhaustive_sound {I : Interp} {s : Spec} {env : Env}
    (hsame : ∀ env', (∀ a ∈ s.assumptions, env' a = true) →
      ∀ x, (I s.subject).impl env' x = (I s.subject).impl env x)
    (h : (points s.range).all (within (I s.subject) env s.measure s.bound) = true) :
    s.Holds I := by
  intro env' henv x hx
  have hx' := List.all_eq_true.mp h x (mem_points hx)
  have heq : within (I s.subject) env' s.measure s.bound x =
      within (I s.subject) env s.measure s.bound x := by
    cases hm : s.measure <;> simp [within, hsame env' henv x]
  rw [heq]; exact hx'

/-- Proof-level and exhaustive evidence give the meaning of the spec. -/
theorem Evidence.holds {I : Interp} {s : Spec} {k : Kind} (e : Evidence I s k)
    (hk : k ≠ .sampled) : s.Holds I := by
  cases e with
  | proof h => exact h
  | exhaustive env hsame h => exact exhaustive_sound hsame h
  | sampled => exact absurd rfl hk

/-- A guarantee: a spec with evidence of kind `k`. -/
structure Guarantee (I : Interp) (k : Kind) where
  spec : Spec
  evidence : Evidence I spec k

/-- A required quantity. -/
structure Requirement where
  measure : Measure
  bound : Nat
  subject : String
  range : Interval
  /-- The assumptions a guarantee may rest on. -/
  allowed : List String
  /-- The evidence kinds the requirement accepts. -/
  accepts : List Kind
  deriving DecidableEq, Repr

/-- The meaning of a requirement: in every environment where the allowed assumptions hold,
the bound holds on every input of the range. -/
def Requirement.Holds (I : Interp) (r : Requirement) : Prop :=
  ∀ env : Env, (∀ a ∈ r.allowed, env a = true) →
    ∀ x, r.range.Mem x → within (I r.subject) env r.measure r.bound x = true

/-- The six checks, in order: measure, subject, range, assumptions, bound, evidence kind. The
bound of `bits` is not read by `within`, so it is not compared either (`bits_bound_ignored`). -/
def checks (s : Spec) (k : Kind) (r : Requirement) : List Bool :=
  [ decide (s.measure = r.measure),
    decide (s.subject = r.subject),
    r.range.sub s.range,
    s.assumptions.all (r.allowed.contains ·),
    decide (s.measure = .bits ∨ s.bound ≤ r.bound),
    r.accepts.contains k ]

/-- The decision: every check passes. No conversion between measures is attempted. -/
def satisfies (s : Spec) (k : Kind) (r : Requirement) : Bool := (checks s k r).all id

theorem satisfies_iff (s : Spec) (k : Kind) (r : Requirement) :
    satisfies s k r = true ↔
      s.measure = r.measure ∧ s.subject = r.subject ∧ r.range.sub s.range = true ∧
        (∀ a ∈ s.assumptions, a ∈ r.allowed) ∧ (s.measure = .bits ∨ s.bound ≤ r.bound) ∧
          k ∈ r.accepts := by
  simp [satisfies, checks, List.all_eq_true]

/-- **Soundness.** A guarantee whose evidence is a proof or an exhaustive run, and that
`satisfies` accepts, meets the requirement's meaning. -/
theorem satisfies_sound {I : Interp} {k : Kind} (g : Guarantee I k) {r : Requirement}
    (h : satisfies g.spec k r = true) (hk : k ≠ .sampled) : r.Holds I := by
  obtain ⟨hm, hs, hr, ha, hb, -⟩ := (satisfies_iff _ _ _).mp h
  intro env henv x hx
  have hg := g.evidence.holds hk env (fun a ha' => henv a (ha a ha')) x (Interval.sub_sound hr hx)
  rw [hm, hs] at hg
  rcases hb with hbits | hb
  · have hr' : r.measure = .bits := hm ▸ hbits
    rw [hr'] at hg ⊢
    exact hg
  · exact within_mono hb hg

/-! ## Fixtures -/

/-- `1.0`, the pattern after it, and two steps after it. -/
def one : UInt32 := 0x3f800000
def oneUp : UInt32 := 0x3f800001
def oneUp2 : UInt32 := 0x3f800002

/-- A subject with expected pattern `e`, exact value `v` and implementation `c` everywhere. -/
def const (e : UInt32) (v : Int) (c : UInt32) : Sem := ⟨fun _ => e, fun _ => v, fun _ _ => c⟩

/-- On a constant subject, the bound does not depend on the environment or the input. -/
theorem within_const (e : UInt32) (v : Int) (c : UInt32) (env : Env) (m : Measure) (b : Nat)
    (x : Int) : within (const e v c) env m b x = within (const e v c) (fun _ => true) m b 0 := by
  cases m <;> rfl

theorem holds_const {I : Interp} {s : Spec} {e : UInt32} {v : Int} {c : UInt32}
    (hI : I s.subject = const e v c)
    (h : within (const e v c) (fun _ => true) s.measure s.bound 0 = true) : s.Holds I := by
  intro env _ x _
  rw [hI, within_const]; exact h

/-- A requirement fails when, at a point of its range, the bound fails in the environment where
every assumption holds. -/
theorem not_holds_at {I : Interp} {r : Requirement} {x : Int} (hx : r.range.Mem x)
    (h : within (I r.subject) (fun _ => true) r.measure r.bound x = false) : ¬ r.Holds I :=
  fun hr => by rw [hr (fun _ => true) (fun _ _ => rfl) x hx] at h; exact Bool.noConfusion h

theorem mem_single (x : Int) : (⟨x, x⟩ : Interval).Mem x := ⟨Int.le_refl x, Int.le_refl x⟩

/-! ## Items 1 and 2: the order of bounds within one measure -/

/-- **Item 1.** One step satisfies two steps, by `satisfies` and by meaning, for every
subject, range and assumptions. -/
theorem one_satisfies_two {I : Interp} (g : Guarantee I .proof) (hm : g.spec.measure = .steps)
    (hb : g.spec.bound = 1) (r : Requirement)
    (hr : r = ⟨.steps, 2, g.spec.subject, g.spec.range, g.spec.assumptions, [.proof]⟩) :
    satisfies g.spec .proof r = true ∧ r.Holds I := by
  have h : satisfies g.spec .proof r = true := by
    subst hr; rw [satisfies_iff]
    exact ⟨hm, rfl, Interval.sub_refl _, fun _ h => h, by simp [hb], List.mem_singleton_self _⟩
  exact ⟨h, satisfies_sound g h (by decide)⟩

/-- The subject of item 2: `1.0` expected, two steps above it computed. -/
def I2 : Interp := fun _ => const one (val one) oneUp2

def s2 : Spec := ⟨.steps, 2, "f", ⟨0, 0⟩, []⟩
def r2 : Requirement := ⟨.steps, 1, "f", ⟨0, 0⟩, [], [.proof]⟩

def g2 : Guarantee I2 .proof := ⟨s2, .proof (holds_const rfl (by decide))⟩

/-- **Item 2.** Two steps does not satisfy one step: the guarantee is proved, the requirement
is false, and `satisfies` refuses the pair. -/
theorem two_not_one : satisfies s2 .proof r2 = false ∧ ¬ r2.Holds I2 :=
  ⟨by decide, not_holds_at (mem_single 0) (by decide)⟩

/-- Capability's decision agrees: `boundedUlps 2` does not satisfy `boundedUlps 1`. -/
theorem two_not_one_capability : (Relation.boundedUlps 2).satisfies (Relation.boundedUlps 1) = false :=
  by decide

/-! ## Item 3: every check is necessary -/

/-- The position `i` of `checks` is necessary: there is a guarantee with evidence of some kind
that passes every other check, fails check `i`, and whose requirement is false. -/
def Necessary (i : Nat) : Prop :=
  ∃ (I : Interp) (s : Spec) (k : Kind) (r : Requirement), Nonempty (Evidence I s k) ∧
    checks s k r = (List.replicate 6 true).set i false ∧ ¬ r.Holds I

/-- `+0` expected, `-0` computed, exact value `0`. -/
def Izero : Interp := fun _ => const 0 0 0x80000000

/-- Measure: an absolute error of `0` (true, `-0` has value `0`) is not the exact bits (false). -/
theorem necessary_measure : Necessary 0 :=
  ⟨Izero, ⟨.absolute, 0, "f", ⟨0, 0⟩, []⟩, .proof, ⟨.bits, 0, "f", ⟨0, 0⟩, [], [.proof]⟩,
    ⟨.proof (holds_const rfl (by decide))⟩, by decide, not_holds_at (mem_single 0) (by decide)⟩

/-- `f` computes `1.0` exactly, `g` two steps above. -/
def Isubj : Interp := fun n => if n = "f" then const one (val one) one else const one (val one) oneUp2

theorem necessary_subject : Necessary 1 :=
  ⟨Isubj, ⟨.steps, 0, "f", ⟨0, 0⟩, []⟩, .proof, ⟨.steps, 0, "g", ⟨0, 0⟩, [], [.proof]⟩,
    ⟨.proof (holds_const rfl (by decide))⟩, by decide, not_holds_at (mem_single 0) (by decide)⟩

/-- Right on every input but `3`. -/
def wrongAt3 : Sem := ⟨fun _ => one, fun _ => val one, fun _ x => if x = 3 then oneUp2 else one⟩

def Irange : Interp := fun _ => wrongAt3

theorem wrongAt3_holds : (⟨.steps, 0, "f", ⟨0, 2⟩, []⟩ : Spec).Holds Irange := by
  intro env _ x hx
  have : x ≠ 3 := by obtain ⟨_, h⟩ := hx; simp at h; omega
  show (Relation.boundedUlps 0).accepts one (if x = 3 then oneUp2 else one) = true
  split
  · exact absurd ‹_› this
  · decide

theorem necessary_range : Necessary 2 :=
  ⟨Irange, ⟨.steps, 0, "f", ⟨0, 2⟩, []⟩, .proof, ⟨.steps, 0, "f", ⟨0, 3⟩, [], [.proof]⟩,
    ⟨.proof wrongAt3_holds⟩, by decide, not_holds_at (x := 3) ⟨by decide, by decide⟩ (by decide)⟩

/-- Right when the assumption `noFtz` holds, wrong otherwise. -/
def Iassume : Interp :=
  fun _ => ⟨fun _ => one, fun _ => val one, fun env _ => if env "noFtz" then one else oneUp2⟩

theorem necessary_assumptions : Necessary 3 := by
  refine ⟨Iassume, ⟨.steps, 0, "f", ⟨0, 0⟩, ["noFtz"]⟩, .proof,
    ⟨.steps, 0, "f", ⟨0, 0⟩, [], [.proof]⟩, ⟨.proof ?_⟩, by decide, ?_⟩
  · intro env henv x _
    have h := henv "noFtz" (List.mem_singleton_self _)
    show (Relation.boundedUlps 0).accepts one (if env "noFtz" then one else oneUp2) = true
    rw [h]; decide
  · intro hr
    have := hr (fun _ => false) (fun _ h => nomatch h) 0 (mem_single 0)
    revert this; decide

theorem necessary_bound : Necessary 4 :=
  ⟨I2, s2, .proof, r2, ⟨g2.evidence⟩, by decide, two_not_one.2⟩

/-- The spec of item 8: steps `0` on `[0, 3]` for `wrongAt3`, which is false at `3`. -/
def s8 : Spec := ⟨.steps, 0, "f", ⟨0, 3⟩, []⟩

/-- A measured maximum of `0` steps on the samples `0, 1, 2`. -/
def sampled8 : Evidence Irange s8 .sampled :=
  .sampled (fun _ => true) [0, 1, 2]
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩)
    (by decide)

theorem s8_false : ¬ s8.Holds Irange := by
  intro h
  have := h (fun _ => true) (fun _ h => nomatch h) 3 ⟨by decide, by decide⟩
  revert this; decide

theorem necessary_kind : Necessary 5 :=
  ⟨Irange, s8, .sampled, ⟨.steps, 0, "f", ⟨0, 3⟩, [], [.proof]⟩, ⟨sampled8⟩, by decide,
    fun h => s8_false fun env henv x hx => h env (fun _ h => nomatch h) x hx⟩

theorem each_check_necessary : ∀ i, i < 6 → Necessary i
  | 0, _ => necessary_measure
  | 1, _ => necessary_subject
  | 2, _ => necessary_range
  | 3, _ => necessary_assumptions
  | 4, _ => necessary_bound
  | 5, _ => necessary_kind
  | _ + 6, h => absurd h (by omega)

/-! ## Item 8: evidence kinds -/

/-- **No evidence of a false spec.** Proof-level and exhaustive evidence for `s8` do not
exist, while sampled evidence does (`sampled8`). -/
theorem no_proof_of_s8 : Evidence Irange s8 .proof → False := fun e => s8_false (e.holds (by decide))
theorem no_exhaustive_of_s8 : Evidence Irange s8 .exhaustive → False :=
  fun e => s8_false (e.holds (by decide))

/-- Sampled evidence with no points exists for every spec, true or false: sampled evidence
records no count and no coverage. -/
def emptySampled (I : Interp) (s : Spec) : Evidence I s .sampled :=
  .sampled (fun _ => true) [] (fun _ h => nomatch h) rfl

/-- **No promotion.** No function whatsoever (in this module or elsewhere) turns sampled
evidence into proof-level or exhaustive evidence for the same spec, uniformly in the subject
and the spec. This is weak: since `emptySampled` gives sampled evidence for every spec, it
holds as soon as one false spec exists (`promotion_refuted_by_empty`), and it says nothing
about a sampled run with many points. It does not say that a particular sample is too small;
it says the type of the evidence never carries `Spec.Holds`. -/
theorem no_promotion
    (f : ∀ (I : Interp) (s : Spec), Evidence I s .sampled → Evidence I s .proof) : False :=
  no_proof_of_s8 (f _ _ sampled8)

theorem promotion_refuted_by_empty
    (f : ∀ (I : Interp) (s : Spec), Evidence I s .sampled → Evidence I s .proof) : False :=
  no_proof_of_s8 (f _ _ (emptySampled Irange s8))

theorem no_promotion_exhaustive
    (f : ∀ (I : Interp) (s : Spec), Evidence I s .sampled → Evidence I s .exhaustive) : False :=
  no_exhaustive_of_s8 (f _ _ sampled8)

/-- A requirement that accepts proofs only is not satisfied by any sampled guarantee,
whatever its bound, measure, subject, range and assumptions. -/
theorem sampled_not_accepted (s : Spec) (r : Requirement) (hr : Kind.sampled ∉ r.accepts) :
    satisfies s .sampled r = false := by
  cases h : satisfies s .sampled r
  · rfl
  · exact absurd ((satisfies_iff _ _ _).mp h).2.2.2.2.2 hr

/-- **`satisfies` is not sound for sampled evidence.** A requirement that accepts `sampled` is
accepted for `s8`, which is false: right on the samples `0, 1, 2`, wrong at `3`. -/
theorem sampled_accepted_unsound :
    satisfies s8 .sampled ⟨.steps, 0, "f", ⟨0, 3⟩, [], [.sampled]⟩ = true ∧
      ¬ (⟨.steps, 0, "f", ⟨0, 3⟩, [], [.sampled]⟩ : Requirement).Holds Irange :=
  ⟨by decide, fun h => s8_false fun env _ x hx => h env (fun _ h => nomatch h) x hx⟩

/-! ## Kinds and the assurance order

The intended mapping to `Evident.Verification.Assurance.Status` is `proof ↦ proven`,
`exhaustive ↦ tested`, `sampled ↦ tested` (`Kind.status`). In Assurance a requirement states a
level and every claim at least as strong meets it. Under the mapping that order cannot tell an
exhaustive run from a sampled one, while only the first gives `Spec.Holds` here: a requirement
for `tested` read through the order accepts sampled evidence, which is unsound for the meaning
(`sampled_accepted_unsound`). That is why this file keeps a flat list `accepts`. The flat list
has the opposite defect: a requirement listing `proof` only rejects exhaustive evidence, which
gives `Spec.Holds` too (`proof_only_rejects_exhaustive`). Connecting the two would need either
a status above `tested` for exhaustive runs, or `accepts` read upward-closed in an order on
kinds (`Kind.le`, where `sampled ≤ exhaustive ≤ proof`); neither is decided here. -/

open Evident.Verification.Assurance (Status) in
/-- The intended status of each kind. -/
def Kind.status : Kind → Status
  | .proof => .proven
  | .exhaustive => .tested
  | .sampled => .tested

/-- A candidate order on kinds: `sampled ≤ exhaustive ≤ proof`. -/
def Kind.rank : Kind → Nat
  | .sampled => 0
  | .exhaustive => 1
  | .proof => 2

def Kind.le (k k' : Kind) : Prop := k.rank ≤ k'.rank

open Evident.Verification.Assurance (Status) in
/-- The status order is monotone in the candidate order, and does not reflect it:
`exhaustive` and `sampled` have the same status. -/
theorem Kind.status_mono (k k' : Kind) (h : k.le k') : k.status ≤ k'.status := by
  cases k <;> cases k' <;> simp [Kind.le, Kind.rank] at h <;> decide

theorem Kind.status_not_reflect : Kind.exhaustive.status = Kind.sampled.status ∧
    ¬ Kind.exhaustive.le Kind.sampled := ⟨rfl, by simp [Kind.le, Kind.rank]⟩

/-- Read upward-closed, the order on kinds is sound for the meaning whenever the least kind the
requirement accepts is not `sampled`: every kind at or above it gives `Spec.Holds`. -/
theorem Kind.holds_of_le {I : Interp} {s : Spec} {k k' : Kind} (hk : k ≠ .sampled)
    (h : k.le k') (e : Evidence I s k') : s.Holds I :=
  e.holds (by cases k <;> cases k' <;> simp_all [Kind.le, Kind.rank])

/-- The flat list: a requirement for `proof` only rejects exhaustive evidence, although that
evidence gives the bound (`exhaustive8_holds`). -/
theorem proof_only_rejects_exhaustive :
    satisfies ⟨.steps, 0, "f", ⟨0, 2⟩, []⟩ .exhaustive ⟨.steps, 0, "f", ⟨0, 2⟩, [], [.proof]⟩ =
      false := by decide

/-- The bound of `bits` is not compared, since `within` does not read it. -/
theorem bits_bound_ignored :
    satisfies ⟨.bits, 5, "f", ⟨0, 0⟩, []⟩ .proof ⟨.bits, 0, "f", ⟨0, 0⟩, [], [.proof]⟩ = true := by
  decide

/-- An exhaustive run over `[0, 2]` of the same subject is evidence, and gives the bound. -/
def exhaustive8 : Evidence Irange ⟨.steps, 0, "f", ⟨0, 2⟩, []⟩ .exhaustive :=
  .exhaustive (fun _ => true) (fun _ _ _ => rfl) (by decide)

theorem exhaustive8_holds : (⟨.steps, 0, "f", ⟨0, 2⟩, []⟩ : Spec).Holds Irange :=
  exhaustive8.holds (by decide)

/-- The premise `hsame` of exhaustive evidence is needed: a run in an environment where
`noFtz` holds checks every input of the range, and the spec without that assumption is false. -/
theorem exhaustive_needs_same_env :
    (points (⟨0, 0⟩ : Interval)).all
        (within (Iassume "f") (fun _ => true) .steps 0) = true ∧
      ¬ (⟨.steps, 0, "f", ⟨0, 0⟩, []⟩ : Spec).Holds Iassume := by
  refine ⟨by decide, fun h => ?_⟩
  have := h (fun _ => false) (fun _ h => nomatch h) 0 (mem_single 0)
  revert this; decide

/-! ## Item 4: exact equality and an error of `0` -/

/-- `bits` is equality of patterns. -/
theorem bits_iff (s : Sem) (env : Env) (b : Nat) (x : Int) :
    within s env .bits b x = true ↔ s.impl env x = s.expected x := by
  simp only [within, Relation.accepts, beq_iff_eq]
  exact eq_comm

/-- An absolute error of `0` is equality of VALUES (with a finite result), not of patterns. -/
theorem abs_zero_iff (s : Sem) (env : Env) (x : Int) :
    within s env .absolute 0 x = true ↔
      isFinite (s.impl env x) = true ∧ val (s.impl env x) = s.exact x := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-- A relative error of `0` is equality of values too. -/
theorem rel_zero_iff (s : Sem) (env : Env) (x : Int) :
    within s env .relative 0 x = true ↔
      isFinite (s.impl env x) = true ∧ val (s.impl env x) = s.exact x := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq, relDen, Nat.zero_mul]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-- **Relative error at an exact zero.** Every relative bound, however large, forces the value
`0`: near an exact zero a relative requirement is a requirement of exactness of the value. -/
theorem rel_at_exact_zero (s : Sem) (env : Env) (x : Int) (h0 : s.exact x = 0) (b : Nat) :
    within s env .relative b x = true ↔
      isFinite (s.impl env x) = true ∧ val (s.impl env x) = 0 := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq, relDen, h0, Int.natAbs_zero,
    Nat.mul_zero]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-- **Zero steps.** `boundedUlps 0` accepts exactly the pairs of equal patterns and the pairs
of zeros of either sign, NaNs excluded. So `0` steps is neither `bits` (it accepts `+0` for
`-0`, and rejects equal NaN patterns, which `bits` accepts) nor a weakening of it. -/
theorem steps_zero_iff (a b : UInt32) :
    (Relation.boundedUlps 0).accepts a b = true ↔
      isNaN a = false ∧ isNaN b = false ∧
        (a = b ∨ (a.toNat % 2 ^ 31 = 0 ∧ b.toNat % 2 ^ 31 = 0)) := by
  have ha := UInt32.toNat_lt a
  have hb := UInt32.toNat_lt b
  rw [← UInt32.toNat_inj]
  simp only [Relation.accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    ulpDist, Evidentc.Backend.F32.isNaN_eq, Evidentc.Backend.F32.key_eq,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    split at h3 <;> split at h3 <;> split at h3 <;> omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    split <;> split <;> split <;> omega

theorem steps_zero_signed_zeros : (Relation.boundedUlps 0).accepts 0 0x80000000 = true ∧
    Relation.exact.accepts 0 0x80000000 = false :=
  ⟨(Relation.boundedUlps_signed_zeros 0).1, (Relation.boundedUlps_signed_zeros 0).2.2⟩

theorem steps_zero_nan : Relation.exact.accepts 0x7fc00000 0x7fc00000 = true ∧
    (Relation.boundedUlps 0).accepts 0x7fc00000 0x7fc00000 = false :=
  Relation.exact_nan_not_boundedUlps 0

/-- An exact zero computed as `-0`: absolute error `0`, relative error `0`, zero steps, and
not the exact bits. -/
theorem negZero_error_zero :
    within (const 0 0 0x80000000) (fun _ => true) .absolute 0 0 = true ∧
      within (const 0 0 0x80000000) (fun _ => true) .relative 0 0 = true ∧
      within (const 0 0 0x80000000) (fun _ => true) .steps 0 0 = true ∧
      within (const 0 0 0x80000000) (fun _ => true) .bits 0 0 = false := by decide

/-! ## Item 5: absolute and relative error -/

/-- **The conversion.** An absolute error `≤ e` with `|exact| ≥ m` gives a relative error
`≤ b / 2^24` whenever `e · 2^24 ≤ b · m`. With `m = 0` it gives a bound only for `e = 0`. -/
theorem abs_to_rel {d e m b : Nat} {v : Int} (habs : d ≤ e) (hm : m ≤ v.natAbs)
    (hb : e * relDen ≤ b * m) : d * relDen ≤ b * v.natAbs :=
  Nat.le_trans (Nat.mul_le_mul_right _ habs) (Nat.le_trans hb (Nat.mul_le_mul_left _ hm))

/-- The conversion as a rule between a guarantee and a requirement of the other measure, under
an explicit fact about the subject (`hmag`), which `satisfies` does not have and does not
check. -/
theorem absToRel_sound {I : Interp} {s : Spec} {r : Requirement} {m : Nat} (hs : s.Holds I)
    (hmeas : s.measure = .absolute) (hreq : r.measure = .relative)
    (hsub : s.subject = r.subject) (hrange : r.range.sub s.range = true)
    (hass : ∀ a ∈ s.assumptions, a ∈ r.allowed)
    (hmag : ∀ x, r.range.Mem x → m ≤ ((I r.subject).exact x).natAbs)
    (hb : s.bound * relDen ≤ r.bound * m) : r.Holds I := by
  intro env henv x hx
  have h := hs env (fun a ha => henv a (hass a ha)) x (Interval.sub_sound hrange hx)
  rw [hmeas, hsub] at h
  rw [hreq]
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, abs_to_rel h.2 (hmag x hx) hb⟩

/-- **Near zero there is no conversion.** Exact `0`, computed the smallest subnormal: an
absolute error of one unit, and no relative bound at all. -/
theorem abs_not_rel_at_zero (b : Nat) :
    within (const 0 0 0x00000001) (fun _ => true) .absolute 1 0 = true ∧
      within (const 0 0 0x00000001) (fun _ => true) .relative b 0 = false := by
  refine ⟨by decide, ?_⟩
  have hv : val 0x00000001 = 1 := by decide
  have hf : isFinite 0x00000001 = true := by decide
  show (isFinite 0x00000001 &&
    decide ((val 0x00000001 - 0).natAbs * relDen ≤ b * (0 : Int).natAbs)) = false
  rw [hv, hf]
  simp [relDen]

/-- The converse conversion: a relative error `≤ b / 2^24` with `|exact| ≤ M` gives an absolute
error `≤ e` whenever `b · M ≤ e · 2^24`. -/
theorem rel_to_abs {d e b M : Nat} {v : Int} (hrel : d * relDen ≤ b * v.natAbs)
    (hM : v.natAbs ≤ M) (he : b * M ≤ e * relDen) : d ≤ e :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans hrel (Nat.le_trans (Nat.mul_le_mul_left _ hM) he))
    (by decide)

/-- Relative to absolute without the bound `M`: one step above `1.0` is a relative error of
`2^-23` (bound `2`) and an absolute error of `2^-23`, that is `2^126` units, not `1` unit. -/
theorem rel_not_abs :
    within (const one (val one) oneUp) (fun _ => true) .relative 2 0 = true ∧
      within (const one (val one) oneUp) (fun _ => true) .absolute 1 0 = false := by decide

/-! ## Item 6: the value difference of two patterns, in ULPs of one of them, and the steps between them

Both quantities here relate two bit patterns. They are the error in ULPs of the exact value
only when the exact value is representable (it is the pattern `a`); an exact value off the
binary32 grid is not treated. Only the non-negative side is proved; the negative side is not
(checked on one concrete pair by the independent review, not stated here).
-/

open Evident.Numerics.Binary32 (expField fracField) in
/-- The unit in the last place of a finite pattern, in units of `2^-149`: `1` in the subnormal
range and in the first normal binade, `2^(E-1)` for biased exponent `E ≥ 1`. -/
def ulpUnits (w : UInt32) : Nat :=
  if expField w.toBitVec = 0 then 1 else 2 ^ (expField w.toBitVec - 1)

open Evident.Numerics.Binary32 in
/-- **Within one binade the two quantities agree.** For two non-negative finite patterns with
the same exponent field, the difference of their values, in ULPs of the first, is the number
of steps between them. -/
theorem sameBinade_error_eq_steps {a b : UInt32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31)
    (he : expField a.toBitVec = expField b.toBitVec) (hf : expField a.toBitVec ≠ 255) :
    (val b - val a).natAbs = ulpDist a b * ulpUnits a := by
  have hka : key a = 2 ^ 31 + a.toNat := by rw [Evidentc.Backend.F32.key_eq]; simp; omega
  have hkb : key b = 2 ^ 31 + b.toNat := by rw [Evidentc.Backend.F32.key_eq]; simp; omega
  have hsa : decide (2 ^ 31 ≤ a.toNat) = false := decide_eq_false (by omega)
  have hsb : decide (2 ^ 31 ≤ b.toNat) = false := decide_eq_false (by omega)
  simp only [val, signedUnits, signBit, units, ulpUnits, ulpDist, hka, hkb, expField, fracField,
    UInt32.toNat_toBitVec] at he hf ⊢
  simp only [hsa, hsb, Bool.false_eq_true, ite_false]
  rw [← he]
  have hTa := Nat.mod_add_div a.toNat (2 ^ 23)
  have hTb := Nat.mod_add_div b.toNat (2 ^ 23)
  have hEab : a.toNat / 2 ^ 23 = b.toNat / 2 ^ 23 := by omega
  generalize hE : a.toNat / 2 ^ 23 % 2 ^ 8 = E at hf ⊢
  by_cases h0 : E = 0
  · subst h0
    simp only [ite_true, Nat.mul_one]
    split <;> omega
  · simp only [h0, ite_false]
    generalize 2 ^ (E - 1) = P
    by_cases hab : a.toNat ≤ b.toNat
    · have hd : (2 ^ 23 + b.toNat % 2 ^ 23) * P - (2 ^ 23 + a.toNat % 2 ^ 23) * P =
          (b.toNat - a.toNat) * P := by rw [← Nat.sub_mul]; congr 1; omega
      have hle : (2 ^ 23 + a.toNat % 2 ^ 23) * P ≤ (2 ^ 23 + b.toNat % 2 ^ 23) * P :=
        Nat.mul_le_mul_right _ (by omega)
      have hc : 2 ^ 31 + a.toNat ≤ 2 ^ 31 + b.toNat := by omega
      simp only [hc, ite_true]
      rw [show 2 ^ 31 + b.toNat - (2 ^ 31 + a.toNat) = b.toNat - a.toNat by omega,
        ← hd]
      generalize (2 ^ 23 + a.toNat % 2 ^ 23) * P = X at hle ⊢
      generalize (2 ^ 23 + b.toNat % 2 ^ 23) * P = Y at hle ⊢
      omega
    · have hd : (2 ^ 23 + a.toNat % 2 ^ 23) * P - (2 ^ 23 + b.toNat % 2 ^ 23) * P =
          (a.toNat - b.toNat) * P := by rw [← Nat.sub_mul]; congr 1; omega
      have hle : (2 ^ 23 + b.toNat % 2 ^ 23) * P ≤ (2 ^ 23 + a.toNat % 2 ^ 23) * P :=
        Nat.mul_le_mul_right _ (by omega)
      have hc : ¬ (2 ^ 31 + a.toNat ≤ 2 ^ 31 + b.toNat) := by omega
      simp only [hc, ite_false]
      rw [show 2 ^ 31 + a.toNat - (2 ^ 31 + b.toNat) = a.toNat - b.toNat by omega,
        ← hd]
      generalize (2 ^ 23 + a.toNat % 2 ^ 23) * P = X at hle ⊢
      generalize (2 ^ 23 + b.toNat % 2 ^ 23) * P = Y at hle ⊢
      omega

/-- **Across a binade boundary they differ, in both directions.** Expected the largest pattern
below `1.0`, computed the pattern after `1.0`: two steps, three ULPs of the expected value.
Expected `1.0`, computed two patterns below it: two steps, one ULP of the expected value. -/
theorem boundary_steps_vs_error :
    (ulpDist 0x3f7fffff 0x3f800001 = 2 ∧
        (val 0x3f800001 - val 0x3f7fffff).natAbs = 3 * ulpUnits 0x3f7fffff) ∧
      (ulpDist 0x3f800000 0x3f7ffffe = 2 ∧
        (val 0x3f7ffffe - val 0x3f800000).natAbs = 1 * ulpUnits 0x3f800000) := by decide

/-- The subnormal range and the first normal binade have the same spacing: no discontinuity at
the smallest normal value. -/
theorem subnormal_boundary :
    ulpDist 0x007fffff 0x00800001 = 2 ∧
      (val 0x00800001 - val 0x007fffff).natAbs = 2 * ulpUnits 0x007fffff := by decide

/-! ## Item 7: special values, per measure

Each line is a theorem checked by the kernel on the patterns named. -/

def posInf : UInt32 := 0x7f800000
def maxFinite : UInt32 := 0x7f7fffff
def qnan : UInt32 := 0x7fc00000

/-- NaN against the same NaN pattern: `bits` accepts, `steps` rejects at every bound; the
value measures reject a NaN result whatever the exact value. -/
theorem special_nan (b : Nat) (v : Int) :
    within (const qnan v qnan) (fun _ => true) .bits b 0 = true ∧
      within (const qnan v qnan) (fun _ => true) .steps b 0 = false ∧
      within (const qnan v qnan) (fun _ => true) .absolute b 0 = false ∧
      within (const qnan v qnan) (fun _ => true) .relative b 0 = false := by
  have : isNaN qnan = true := by decide
  have hf : isFinite qnan = false := by decide
  simp [within, const, Relation.accepts, this, hf]

/-- `+∞`: `steps` accepts `+∞` for `+∞` at `0` and for the largest finite value at `1`; the
value measures reject an infinite result at every bound. -/
theorem special_inf (b : Nat) (v : Int) :
    within (const posInf v posInf) (fun _ => true) .steps 0 0 = true ∧
      within (const maxFinite v posInf) (fun _ => true) .steps 1 0 = true ∧
      within (const maxFinite v posInf) (fun _ => true) .absolute b 0 = false ∧
      within (const maxFinite v posInf) (fun _ => true) .relative b 0 = false := by
  have hf : isFinite posInf = false := by decide
  refine ⟨(Relation.boundedUlps_accepts_inf 0).1, Relation.boundedUlps_maxFinite_inf 1 (by decide),
    ?_, ?_⟩ <;> simp [within, const, hf]

/-- Subnormals: one step at the smallest subnormal is a relative error of 100 % (bound
`2^24`), not of `2^-23` (bound `2`) as at `1.0`. -/
theorem special_subnormal :
    within (const 1 1 2) (fun _ => true) .steps 1 0 = true ∧
      within (const 1 1 2) (fun _ => true) .relative (2 ^ 24 - 1) 0 = false ∧
      within (const 1 1 2) (fun _ => true) .relative (2 ^ 24) 0 = true ∧
      within (const one (val one) oneUp) (fun _ => true) .relative 2 0 = true := by decide

end Quant2

/-! Axiom reports of the theorems above, read by `scripts/check-axioms.py`. -/

#print axioms Quant2.within_mono
#print axioms Quant2.exhaustive_sound
#print axioms Quant2.Evidence.holds
#print axioms Quant2.satisfies_iff
#print axioms Quant2.satisfies_sound
#print axioms Quant2.one_satisfies_two
#print axioms Quant2.two_not_one
#print axioms Quant2.two_not_one_capability
#print axioms Quant2.each_check_necessary
#print axioms Quant2.no_proof_of_s8
#print axioms Quant2.no_exhaustive_of_s8
#print axioms Quant2.no_promotion
#print axioms Quant2.no_promotion_exhaustive
#print axioms Quant2.promotion_refuted_by_empty
#print axioms Quant2.sampled_accepted_unsound
#print axioms Quant2.Kind.status_mono
#print axioms Quant2.Kind.status_not_reflect
#print axioms Quant2.Kind.holds_of_le
#print axioms Quant2.proof_only_rejects_exhaustive
#print axioms Quant2.bits_bound_ignored
#print axioms Quant2.sampled_not_accepted
#print axioms Quant2.exhaustive8_holds
#print axioms Quant2.exhaustive_needs_same_env
#print axioms Quant2.bits_iff
#print axioms Quant2.abs_zero_iff
#print axioms Quant2.rel_zero_iff
#print axioms Quant2.rel_at_exact_zero
#print axioms Quant2.steps_zero_iff
#print axioms Quant2.steps_zero_signed_zeros
#print axioms Quant2.steps_zero_nan
#print axioms Quant2.negZero_error_zero
#print axioms Quant2.abs_to_rel
#print axioms Quant2.absToRel_sound
#print axioms Quant2.abs_not_rel_at_zero
#print axioms Quant2.rel_to_abs
#print axioms Quant2.rel_not_abs
#print axioms Quant2.sameBinade_error_eq_steps
#print axioms Quant2.boundary_steps_vs_error
#print axioms Quant2.subnormal_boundary
#print axioms Quant2.special_nan
#print axioms Quant2.special_inf
#print axioms Quant2.special_subnormal
