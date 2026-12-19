/-!
# Quantitative requirements: when does one numeric guarantee meet another?

A research prototype. It imports Lean core only and is compiled on its own
(`lean Quantities.lean`); it is not part of any library of this repository.

Question: can "same subject, same input range, same error measure, same assumptions: a
guarantee of 1 ULP meets a requirement of 2 ULP" be stated and proved sound, without
conflating different error measures and without promoting a measured result to a proof?

Three designs are compared (the record is `README.md`):

* **A**: opaque claim ids and one hand-written derivation rule per pair (`DesignA`);
* **B**: typed quantities, compared only within one measure (`Spec.implies`);
* **C**: an extensible set of rules, each carrying its soundness proof, of which B is one
  rule and conversions between measures are others (`Rule`, `impliesBy`).

## The numeric setting, and what it simplifies

* A mathematical value is an `Int`. The exact function is `Int → Int`: it has no special
  values. The implementation returns a `Result`: a finite value, `-0`, an infinity or a NaN.
* `ulp v` is the unit in the last place of a toy binary format with a 3-bit significand
  whose smallest unit is `1`: `1` for `|v| < 8`, `2` for `8 ≤ |v| < 16`, `4` for
  `16 ≤ |v| < 32`, and so on. Magnitudes below `4` play the part of the subnormal range
  (the unit no longer shrinks with the value). There is no largest finite value in the
  main model; `Line` has one.
* Bounds are natural numbers: whole units for `absolute`, whole ULPs for the two ULP
  measures, and parts of `relDen = 1024` for `relative`. Half-ULP bounds and bounds that
  depend on the input are not modelled.
* A domain is an interval of integers or a finite sample.

Every theorem below is about this setting. Nothing here is a statement about binary32.
-/

namespace QuantitativeRequirements

/-! ## Results and special values -/

/-- What the implementation returns. `finite 0` is `+0`. -/
inductive Result where
  | finite (v : Int)
  | negZero
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- The unit in the last place of `v` in the toy format (3-bit significand, smallest unit 1). -/
def ulp (v : Int) : Nat := 2 ^ (Nat.log2 v.natAbs - 2)

#guard [0, 3, 4, 7, 8, 15, 16, 31, 32].map ulp = [1, 1, 1, 1, 2, 2, 4, 4, 8]
#guard ulp (-9) = 2

/-- The denominator of a relative bound: `relative` with bound `r` means `r / 1024`. -/
def relDen : Nat := 1024

/-! ## Measures

Eight distinctions are kept. Six are measures; the other two, a measured maximum and a
proven bound, are a matter of the domain (`Domain.sample`, `Domain.interval`) and of the
status of the guarantee (`Status`), and are treated below. -/

/-- How the error of a computed value against the exact value is measured. -/
inductive Measure where
  /-- The result is the canonical encoding of the exact value: finite, and `+0` for zero. -/
  | exactBits
  /-- The result has the exact value; `-0` counts as zero. -/
  | exactValue
  /-- `|computed - exact| ≤ bound`. -/
  | absolute
  /-- `|computed - exact| ≤ bound / relDen · |exact|`. -/
  | relative
  /-- `|computed - exact| ≤ bound · ulp exact`. -/
  | ulpExact
  /-- `|computed - exact| ≤ bound · ulp computed`. -/
  | ulpComputed
  deriving DecidableEq, Repr

namespace Measure

/-- The unit of the measure at an exact value `e` and a computed value `c`. The two exact
measures have unit `0`: no error is allowed, whatever the bound. -/
def unit : Measure → Int → Int → Nat
  | exactBits, _, _ | exactValue, _, _ => 0
  | absolute, _, _ => 1
  | relative, e, _ => e.natAbs
  | ulpExact, e, _ => ulp e
  | ulpComputed, _, c => ulp c

/-- The factor on the error side: `relDen` for `relative`, `1` otherwise. -/
def scale : Measure → Nat
  | relative => relDen
  | _ => 1

/-- The two exact measures. -/
def isExact : Measure → Bool
  | exactBits | exactValue => true
  | _ => false

/-- The measure tells encodings apart (`-0` from `+0`). -/
def bitwise : Measure → Bool
  | exactBits => true
  | _ => false

end Measure

/-- The finite value `c` is within `b` units of the measure `m` of the exact value `e`. -/
def close (m : Measure) (b : Nat) (e c : Int) : Prop :=
  (c - e).natAbs * m.scale ≤ b * m.unit e c

instance (m : Measure) (b : Nat) (e c : Int) : Decidable (close m b e c) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- What a specification says about results that are not finite. The error bound itself
says nothing about them: only the policy does. -/
structure Policy where
  nanOk : Bool
  infOk : Bool
  deriving DecidableEq, Repr

/-- Every result is finite (or `-0`). -/
def Policy.strict : Policy := ⟨false, false⟩

/-- `p` allows nothing that `q` forbids. -/
def Policy.le (p q : Policy) : Bool := (!p.nanOk || q.nanOk) && (!p.infOk || q.infOk)

/-- The result `r` is accepted for the exact value `e`. A bitwise measure accepts the one
encoding `finite e` and nothing else, whatever the policy. -/
def accepts (m : Measure) (b : Nat) (pol : Policy) (e : Int) : Result → Bool
  | .finite c => decide (close m b e c)
  | .negZero => !m.bitwise && decide (close m b e 0)
  | .posInf | .negInf => !m.bitwise && pol.infOk
  | .nan => !m.bitwise && pol.nanOk

/-! ## Domains -/

/-- Where a specification applies: every integer of an interval, or the points of a finite
sample. A statement over a sample is what a measurement gives: it says nothing outside. -/
inductive Domain where
  | interval (lo hi : Int)
  | sample (xs : List Int)
  deriving Repr

/-- The points of a domain. -/
def Domain.points : Domain → List Int
  | interval lo hi => (List.range (hi + 1 - lo).toNat).map fun (i : Nat) => lo + (i : Int)
  | sample xs => xs

/-- The points of an interval are exactly the integers between its ends. -/
theorem Domain.mem_interval {lo hi x : Int} :
    x ∈ (Domain.interval lo hi).points ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [Domain.points, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi', rfl⟩
    omega
  · intro h
    exact ⟨(x - lo).toNat, by omega, by omega⟩

/-- A decidable, sound and incomplete inclusion: an interval is never found inside a
sample, even a sample that happens to list every point of it. -/
def Domain.subset : Domain → Domain → Bool
  | interval a b, interval c d => decide (c ≤ a ∧ b ≤ d)
  | sample xs, interval c d => xs.all fun x => decide (c ≤ x ∧ x ≤ d)
  | sample xs, sample ys => xs.all fun x => ys.contains x
  | interval _ _, sample _ => false

theorem Domain.subset_sound {d d' : Domain} (h : d.subset d' = true) :
    ∀ x ∈ d.points, x ∈ d'.points := by
  intro x hx
  cases d with
  | interval a b =>
    cases d' with
    | interval c d =>
      have := Domain.mem_interval.1 hx
      have h' : c ≤ a ∧ b ≤ d := by simpa [Domain.subset] using h
      exact Domain.mem_interval.2 (by omega)
    | sample ys => simp [Domain.subset] at h
  | sample xs =>
    cases d' with
    | interval c d =>
      have h' := (List.all_eq_true.1 h) x hx
      exact Domain.mem_interval.2 (by simpa using h')
    | sample ys =>
      have h' := (List.all_eq_true.1 h) x hx
      simpa [Domain.points] using h'

/-! ## Specifications -/

/-- A quantitative specification: a measure, a bound, a domain and a policy for results that
are not finite. -/
structure Spec where
  measure : Measure
  bound : Nat
  domain : Domain
  policy : Policy
  deriving Repr

/-- `impl` meets the specification against `exact`: on every point of the domain, the result
is accepted. -/
def Spec.Holds (s : Spec) (exact : Int → Int) (impl : Int → Result) : Prop :=
  ∀ x ∈ s.domain.points, accepts s.measure s.bound s.policy (exact x) (impl x) = true

instance (s : Spec) (exact : Int → Int) (impl : Int → Result) : Decidable (s.Holds exact impl) :=
  inferInstanceAs (Decidable (∀ x ∈ _, _))

/-- The part of an implication that does not depend on the measures: the requirement's
domain lies in the guarantee's, a bitwise requirement needs a bitwise guarantee, and the
guarantee's policy allows nothing that the requirement's forbids. -/
def Spec.frame (s t : Spec) : Bool :=
  t.domain.subset s.domain && (!t.measure.bitwise || s.measure.bitwise) &&
    (s.measure.bitwise || s.policy.le t.policy)

/-- The frame, with a transfer of closeness at every point of the requirement's domain,
transfers the specification. Every rule below is an instance. -/
theorem Spec.transfer {s t : Spec} {exact : Int → Int} {impl : Int → Result}
    (hf : s.frame t = true)
    (hc : ∀ x ∈ t.domain.points, ∀ c,
      close s.measure s.bound (exact x) c → close t.measure t.bound (exact x) c)
    (h : s.Holds exact impl) : t.Holds exact impl := by
  simp only [Spec.frame, Bool.and_eq_true] at hf
  obtain ⟨⟨hsub, hbits⟩, hpol⟩ := hf
  intro x hx
  have hs := h x (Domain.subset_sound hsub x hx)
  have hcx := hc x hx
  cases hr : impl x with
  | finite c =>
    rw [hr] at hs
    simp only [accepts, decide_eq_true_eq] at hs ⊢
    exact hcx c hs
  | negZero =>
    rw [hr] at hs
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs ⊢
    refine ⟨?_, hcx 0 hs.2⟩
    simpa [hs.1] using hbits
  | posInf =>
    rw [hr] at hs
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true'] at hs ⊢
    simp [hs.1, Policy.le, hs.2] at hbits hpol
    exact ⟨hbits, hpol.2⟩
  | negInf =>
    rw [hr] at hs
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true'] at hs ⊢
    simp [hs.1, Policy.le, hs.2] at hbits hpol
    exact ⟨hbits, hpol.2⟩
  | nan =>
    rw [hr] at hs
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true'] at hs ⊢
    simp [hs.1, Policy.le, hs.2] at hbits hpol
    exact ⟨hbits, hpol.1⟩

/-! ## Design B: typed quantities, compared within one measure

Rules 1 to 3: the same measure with a larger bound, an exact guarantee for any measure, a
narrower domain, and a policy that forbids at least as much. -/

/-- Within one measure the bound may grow; an exact guarantee gives every bound. -/
def sameMeasure (m : Measure) (b : Nat) (m' : Measure) (b' : Nat) : Bool :=
  m.isExact || (m == m' && decide (b ≤ b'))

theorem close_of_exact {m : Measure} (hm : m.isExact = true) {b : Nat} {e c : Int}
    (h : close m b e c) (m' : Measure) (b' : Nat) : close m' b' e c := by
  have h0 : (c - e).natAbs = 0 := by
    cases m <;> simp_all [close, Measure.unit, Measure.scale, Measure.isExact]
  simp [close, h0]

theorem close_mono {m : Measure} {b b' : Nat} (hb : b ≤ b') {e c : Int} (h : close m b e c) :
    close m b' e c :=
  Nat.le_trans h (Nat.mul_le_mul_right _ hb)

/-- **Design B.** The guarantee `s` implies the requirement `t`. -/
def Spec.implies (s t : Spec) : Bool :=
  s.frame t && sameMeasure s.measure s.bound t.measure t.bound

/-- **Soundness of design B.** -/
theorem Spec.implies_sound {s t : Spec} (h : s.implies t = true) {exact : Int → Int}
    {impl : Int → Result} (hs : s.Holds exact impl) : t.Holds exact impl := by
  simp only [Spec.implies, Bool.and_eq_true] at h
  refine Spec.transfer h.1 (fun x _ c hc => ?_) hs
  have h2 := h.2
  simp only [sameMeasure, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h2
  rcases h2 with hex | ⟨hm, hb⟩
  · exact close_of_exact hex hc _ _
  · rw [← hm]
    exact close_mono hb hc

/-- The question of the study, in design B: one theorem for every pair of bounds, of every
measure, on every domain and policy. -/
theorem bound_le_implies (m : Measure) (d : Domain) (p : Policy) {b b' : Nat} (hb : b ≤ b')
    {exact : Int → Int} {impl : Int → Result}
    (h : (Spec.mk m b d p).Holds exact impl) : (Spec.mk m b' d p).Holds exact impl := by
  refine Spec.transfer ?_ (fun x _ c hc => close_mono hb hc) h
  have hd : d.subset d = true := by
    cases d with
    | interval a b => simp [Domain.subset]
    | sample xs => simp [Domain.subset]
  cases m <;> simp [Spec.frame, hd, Measure.bitwise, Policy.le]

/-- 1 ULP (of the exact value) meets 2 ULP, decided by evaluation. -/
example : (Spec.mk .ulpExact 1 (.interval 0 100) .strict).implies
    (Spec.mk .ulpExact 2 (.interval 0 100) .strict) = true := by decide

-- Rule 3, a narrower domain; rule 2, an exact guarantee for a bound of another measure.
#guard (Spec.mk .ulpExact 1 (.interval 0 100) .strict).implies
  (Spec.mk .ulpExact 1 (.interval 10 20) .strict)
#guard (Spec.mk .exactValue 0 (.interval 0 100) .strict).implies
  (Spec.mk .relative 3 (.interval 0 100) .strict)
#guard (Spec.mk .exactBits 0 (.interval 0 100) .strict).implies
  (Spec.mk .exactValue 0 (.interval 0 100) .strict)
-- A proven bound over an interval covers a sample inside it; a stricter policy covers a laxer.
#guard (Spec.mk .absolute 1 (.interval 0 100) .strict).implies
  (Spec.mk .absolute 1 (.sample [3, 5, 8]) ⟨true, true⟩)
-- Design B never crosses measures (other than from an exact one).
#guard !(Spec.mk .absolute 0 (.interval 0 100) .strict).implies
  (Spec.mk .relative 1024 (.interval 0 100) .strict)

/-! ## Design C: rules with side conditions

A conversion between measures needs a fact about the subject: how large the exact value is
on the domain. Such a fact is a `Range`. A `Rule` is a decision procedure with its proof of
soundness, so that a rule cannot be added without a theorem. -/

/-- A fact about the exact function: on the interval, its magnitude is between `magLo` and
`magHi`. -/
structure Range where
  lo : Int
  hi : Int
  magLo : Nat
  magHi : Nat
  deriving Repr

/-- The fact is true of `exact`. -/
def Range.Valid (k : Range) (exact : Int → Int) : Prop :=
  ∀ x ∈ (Domain.interval k.lo k.hi).points, k.magLo ≤ (exact x).natAbs ∧ (exact x).natAbs ≤ k.magHi

instance (k : Range) (exact : Int → Int) : Decidable (k.Valid exact) :=
  inferInstanceAs (Decidable (∀ x ∈ _, _))

/-- The fact covers the domain. -/
def Range.covers (k : Range) (d : Domain) : Bool := d.subset (.interval k.lo k.hi)

/-- A rule of implication with its proof of soundness. -/
structure Rule where
  applies : Range → Spec → Spec → Bool
  sound : ∀ {k s t}, applies k s t = true → ∀ {exact : Int → Int} {impl : Int → Result},
    k.Valid exact → s.Holds exact impl → t.Holds exact impl

/-- Design B as one rule. It uses no fact. -/
def Rule.sameMeasure : Rule where
  applies := fun _ s t => s.implies t
  sound := fun h _ _ _ hs => Spec.implies_sound h hs

/-- A conversion between two measures: the frame, the two measures, the fact covering the
requirement's domain, and a condition on the two bounds and the fact. -/
def conversion (m m' : Measure) (cond : Range → Nat → Nat → Bool) (k : Range) (s t : Spec) : Bool :=
  s.frame t && s.measure == m && t.measure == m' && k.covers t.domain && cond k s.bound t.bound

theorem conversion_sound {m m' : Measure} {cond : Range → Nat → Nat → Bool}
    (hcond : ∀ k b b', cond k b b' = true → ∀ e c : Int,
      k.magLo ≤ e.natAbs → e.natAbs ≤ k.magHi → close m b e c → close m' b' e c)
    {k : Range} {s t : Spec} (h : conversion m m' cond k s t = true)
    {exact : Int → Int} {impl : Int → Result} (hk : k.Valid exact) (hs : s.Holds exact impl) :
    t.Holds exact impl := by
  simp only [conversion, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hf, hm⟩, hm'⟩, hcov⟩, hc⟩ := h
  refine Spec.transfer hf (fun x hx c hcl => ?_) hs
  have hr := hk x (Domain.subset_sound hcov x hx)
  rw [hm']
  rw [hm] at hcl
  exact hcond k _ _ hc _ c hr.1 hr.2 hcl

/-- **Absolute to relative.** Needs a lower bound on the magnitude of the exact value:
`a ≤ r / relDen · magLo`. -/
def Rule.absToRel : Rule where
  applies := conversion .absolute .relative fun k a r => decide (a * relDen ≤ r * k.magLo)
  sound := conversion_sound fun k a r hc e c hlo _ h => by
    have hc : a * relDen ≤ r * k.magLo := by simpa using hc
    have h : (c - e).natAbs ≤ a := by simpa [close, Measure.unit, Measure.scale] using h
    show (c - e).natAbs * relDen ≤ r * e.natAbs
    exact Nat.le_trans (Nat.mul_le_mul_right _ h)
      (Nat.le_trans hc (Nat.mul_le_mul_left _ hlo))

/-- **Relative to absolute.** Needs an upper bound on the magnitude of the exact value:
`r / relDen · magHi ≤ a`. -/
def Rule.relToAbs : Rule where
  applies := conversion .relative .absolute fun k r a => decide (r * k.magHi ≤ a * relDen)
  sound := conversion_sound fun k r a hc e c _ hhi h => by
    have hc : r * k.magHi ≤ a * relDen := by simpa using hc
    have h : (c - e).natAbs * relDen ≤ r * e.natAbs := h
    have : (c - e).natAbs * relDen ≤ a * relDen :=
      Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ hhi) hc)
    have : (c - e).natAbs ≤ a := Nat.le_of_mul_le_mul_right this (by decide)
    simpa [close, Measure.unit, Measure.scale] using this

/-- Above the subnormal range, a unit in the last place is at most a quarter of the value
(a 3-bit significand). -/
theorem ulp_mul_four_le {e : Int} (h : 4 ≤ e.natAbs) : ulp e * 4 ≤ e.natAbs := by
  have hne : e.natAbs ≠ 0 := by omega
  have h2 : 2 ≤ e.natAbs.log2 := (Nat.le_log2 hne).2 h
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h2
  have hself := Nat.log2_self_le hne
  unfold ulp
  rw [hj] at hself ⊢
  have : 2 ^ (2 + j - 2) * 4 = 2 ^ (2 + j) := by
    rw [Nat.add_sub_cancel_left, Nat.add_comm 2 j, Nat.pow_add]
  omega

/-- **ULP of the exact value to relative.** Needs the domain to stay out of the subnormal
range (`4 ≤ magLo`); then `n` ULP is at most `n / 4` relative, that is `256 · n / relDen`. -/
def Rule.ulpExactToRel : Rule where
  applies := conversion .ulpExact .relative fun k n r =>
    decide (4 ≤ k.magLo) && decide (n * 256 ≤ r)
  sound := conversion_sound fun k n r hc e c hlo _ h => by
    have hc : 4 ≤ k.magLo ∧ n * 256 ≤ r := by simpa using hc
    have h : (c - e).natAbs ≤ n * ulp e := by
      simpa [close, Measure.unit, Measure.scale] using h
    have hu := ulp_mul_four_le (Nat.le_trans hc.1 hlo)
    show (c - e).natAbs * relDen ≤ r * e.natAbs
    calc (c - e).natAbs * relDen ≤ n * ulp e * relDen := Nat.mul_le_mul_right _ h
      _ = n * 256 * (ulp e * 4) := by
        simp only [relDen, Nat.mul_assoc, Nat.mul_left_comm (ulp e) 256 4]
      _ ≤ r * e.natAbs := Nat.mul_le_mul hc.2 hu

/-- **Design C.** Some rule of the list applies. -/
def impliesBy (rules : List Rule) (k : Range) (s t : Spec) : Bool :=
  rules.any fun r => r.applies k s t

/-- **Soundness of design C**, for every list of rules: each rule brought its proof. -/
theorem impliesBy_sound {rules : List Rule} {k : Range} {s t : Spec}
    (h : impliesBy rules k s t = true) {exact : Int → Int} {impl : Int → Result}
    (hk : k.Valid exact) (hs : s.Holds exact impl) : t.Holds exact impl := by
  obtain ⟨r, _, hr⟩ := List.any_eq_true.1 h
  exact r.sound hr hk hs

/-- Two steps through a named intermediate specification (transitivity is not searched). -/
def impliesVia (rules : List Rule) (k : Range) (s mid t : Spec) : Bool :=
  impliesBy rules k s mid && impliesBy rules k mid t

theorem impliesVia_sound {rules : List Rule} {k : Range} {s mid t : Spec}
    (h : impliesVia rules k s mid t = true) {exact : Int → Int} {impl : Int → Result}
    (hk : k.Valid exact) (hs : s.Holds exact impl) : t.Holds exact impl := by
  simp only [impliesVia, Bool.and_eq_true] at h
  exact impliesBy_sound h.2 hk (impliesBy_sound h.1 hk hs)

/-- The rules of this study. -/
def rules : List Rule := [.sameMeasure, .absToRel, .relToAbs, .ulpExactToRel]

/-- No fact: an empty interval, valid for every function, covering no non-empty domain. -/
def Range.none : Range := ⟨0, -1, 0, 0⟩

theorem Range.none_valid (exact : Int → Int) : Range.none.Valid exact := by
  intro x hx
  have := Domain.mem_interval (lo := 0) (hi := -1) |>.1 hx
  omega

section Examples

/-- On `[16, 31]` the exact value (the identity) has magnitude between 16 and 31. -/
private def k16 : Range := ⟨16, 31, 16, 31⟩

example : k16.Valid id := by decide

private def dom : Domain := .interval 16 31

-- 1 unit absolute is 64/1024 relative where the magnitude is at least 16, and no better.
#guard impliesBy rules k16 ⟨.absolute, 1, dom, .strict⟩ ⟨.relative, 64, dom, .strict⟩
#guard !impliesBy rules k16 ⟨.absolute, 1, dom, .strict⟩ ⟨.relative, 63, dom, .strict⟩
-- 64/1024 relative is 2 units absolute where the magnitude is at most 31, and not 1.
#guard impliesBy rules k16 ⟨.relative, 64, dom, .strict⟩ ⟨.absolute, 2, dom, .strict⟩
#guard !impliesBy rules k16 ⟨.relative, 64, dom, .strict⟩ ⟨.absolute, 1, dom, .strict⟩
-- 1 ULP of the exact value is 256/1024 relative, then 8 units absolute, in two steps.
#guard impliesVia rules k16 ⟨.ulpExact, 1, dom, .strict⟩ ⟨.relative, 256, dom, .strict⟩
  ⟨.absolute, 8, dom, .strict⟩
-- Without a fact, or outside the interval the fact covers, no conversion applies.
#guard !impliesBy rules .none ⟨.absolute, 1, dom, .strict⟩ ⟨.relative, 64, dom, .strict⟩
#guard !impliesBy rules k16 ⟨.absolute, 1, .interval 0 31, .strict⟩
  ⟨.relative, 64, .interval 0 31, .strict⟩
-- Design B is a rule of design C: within one measure nothing changes.
#guard impliesBy rules .none ⟨.ulpExact, 1, dom, .strict⟩ ⟨.ulpExact, 2, dom, .strict⟩

end Examples

/-! ## Refused rules

Each theorem gives an exact function and an implementation for which the first
specification holds and the second does not, and records that no rule of this study accepts
the pair, even with a fact (`Range`) that is true of the exact function. A procedure that
accepted the pair would be unsound. -/

/-- The shape of a refusal: `s` holds, `t` does not, and the rules refuse `s ⟹ t` under the
fact `k`, which is true of `exact`. -/
def Refused (k : Range) (s t : Spec) (exact : Int → Int) (impl : Int → Result) : Prop :=
  k.Valid exact ∧ s.Holds exact impl ∧ ¬ t.Holds exact impl ∧ impliesBy rules k s t = false

instance (k : Range) (s t : Spec) (exact : Int → Int) (impl : Int → Result) :
    Decidable (Refused k s t exact impl) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def at_ (x : Int) : Domain := .interval x x

/-- The bound does not shrink: 2 ULP is not 1 ULP (exact 4, computed 6). -/
theorem refused_smaller_bound :
    Refused .none ⟨.ulpExact, 2, at_ 4, .strict⟩ ⟨.ulpExact, 1, at_ 4, .strict⟩
      id (fun _ => .finite 6) := by decide

/-- **ULP of the exact value is not ULP of the computed value**, at a binade boundary:
exact 8 (unit 2), computed 6 (unit 1), error 2: one ULP of the exact value, two of the
computed one. -/
theorem refused_ulpExact_to_ulpComputed :
    Refused ⟨8, 8, 8, 8⟩ ⟨.ulpExact, 1, at_ 8, .strict⟩ ⟨.ulpComputed, 1, at_ 8, .strict⟩
      id (fun _ => .finite 6) := by decide

/-- The other direction: exact 6 (unit 1), computed 8 (unit 2), error 2. -/
theorem refused_ulpComputed_to_ulpExact :
    Refused ⟨6, 6, 6, 6⟩ ⟨.ulpComputed, 1, at_ 6, .strict⟩ ⟨.ulpExact, 1, at_ 6, .strict⟩
      id (fun _ => .finite 8) := by decide

/-- Doubling the bound does not repair it: the factor between the two units is not bounded
once the error spans several binades. Exact 16 (unit 4), computed 0 (unit 1), error 16:
4 ULP of the exact value, 16 of the computed one. -/
theorem refused_ulpExact_to_twice_ulpComputed :
    Refused ⟨16, 16, 16, 16⟩ ⟨.ulpExact, 4, at_ 16, .strict⟩ ⟨.ulpComputed, 8, at_ 16, .strict⟩
      id (fun _ => .finite 0) := by decide

/-- **Absolute to relative near zero**: exact 0, computed 1. No relative bound holds. -/
theorem refused_abs_to_rel_at_zero (r : Nat) :
    ¬ close .relative r 0 1 ∧ close .absolute 1 0 1 := by
  simp [close, Measure.unit, Measure.scale, relDen]

theorem refused_abs_to_rel :
    Refused ⟨0, 0, 0, 0⟩ ⟨.absolute, 1, at_ 0, .strict⟩ ⟨.relative, 100 * relDen, at_ 0, .strict⟩
      (fun _ => 0) (fun _ => .finite 1) := by decide

/-- **Relative to absolute without a bound on the magnitude**: for every absolute bound `a`
there is a value with a relative error of 100 % (computed 0) and an absolute error above `a`. -/
theorem refused_rel_to_abs_unbounded (a : Nat) :
    close .relative relDen ((a : Int) + 1) 0 ∧ ¬ close .absolute a ((a : Int) + 1) 0 := by
  simp only [close, Measure.unit, Measure.scale]
  have h1 : ((0 : Int) - ((a : Int) + 1)).natAbs = a + 1 := by omega
  have h2 : ((a : Int) + 1).natAbs = a + 1 := by omega
  rw [h1, h2]
  constructor
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  · omega

/-- With a fact whose upper bound is too large for the requested absolute bound. -/
theorem refused_rel_to_abs :
    Refused ⟨1000, 1000, 1000, 1000⟩ ⟨.relative, relDen, at_ 1000, .strict⟩
      ⟨.absolute, 999, at_ 1000, .strict⟩ id (fun _ => .finite 0) := by decide

/-- **ULP to relative in the subnormal range**: exact 1, computed 2: one ULP, and a relative
error of 100 %, although one ULP is 25 % above the subnormal range. -/
theorem refused_ulp_to_rel_subnormal :
    Refused ⟨1, 1, 1, 1⟩ ⟨.ulpExact, 1, at_ 1, .strict⟩ ⟨.relative, 256, at_ 1, .strict⟩
      id (fun _ => .finite 2) := by decide

/-- **A measured maximum is not a bound.** The sample `[0, 1, 2]` shows no error; the
implementation is wrong at 3, which the sample misses. -/
theorem refused_measured_as_bound :
    Refused .none ⟨.absolute, 0, .sample [0, 1, 2], .strict⟩ ⟨.absolute, 0, .interval 0 3, .strict⟩
      id (fun x => .finite (if x = 3 then 100 else x)) := by decide

/-- No specification over a sample implies one over an interval in design B, whatever the
bounds, even from an exact measure, and even when the sample lists every point. -/
theorem measured_never_implies_bound (m m' : Measure) (b b' : Nat) (p p' : Policy)
    (xs : List Int) (lo hi : Int) :
    (Spec.mk m b (.sample xs) p).implies (Spec.mk m' b' (.interval lo hi) p') = false := by
  simp [Spec.implies, Spec.frame, Domain.subset]

/-- The same for every rule of this study. -/
theorem measured_never_implies_bound_by_rules (k : Range) (m m' : Measure) (b b' : Nat)
    (p p' : Policy) (xs : List Int) (lo hi : Int) :
    impliesBy rules k (Spec.mk m b (.sample xs) p) (Spec.mk m' b' (.interval lo hi) p') = false := by
  simp [impliesBy, rules, Rule.sameMeasure, Rule.absToRel, Rule.relToAbs, Rule.ulpExactToRel,
    conversion, Spec.implies, Spec.frame, Domain.subset]

/-- **A bound on a smaller domain is not a bound on a larger one**: right on `[0, 2]`, wrong
at 3. -/
theorem refused_wider_domain :
    Refused .none ⟨.absolute, 0, .interval 0 2, .strict⟩ ⟨.absolute, 0, .interval 0 3, .strict⟩
      id (fun x => .finite (if x = 3 then 100 else x)) := by decide

/-- **A laxer policy does not give a stricter one**: an implementation that returns a NaN
meets every bound under a policy that allows NaN, and none under one that does not. -/
theorem refused_laxer_policy :
    Refused .none ⟨.absolute, 0, at_ 0, ⟨true, false⟩⟩ ⟨.absolute, 0, at_ 0, .strict⟩
      id (fun _ => .nan) := by decide

/-- The same for an infinity. -/
theorem refused_laxer_policy_inf :
    Refused .none ⟨.absolute, 0, at_ 0, ⟨false, true⟩⟩ ⟨.absolute, 0, at_ 0, .strict⟩
      id (fun _ => .posInf) := by decide

/-- **The exact value is not the exact bits**: `-0` for an exact zero. -/
theorem refused_value_as_bits :
    Refused .none ⟨.exactValue, 0, at_ 0, .strict⟩ ⟨.exactBits, 0, at_ 0, .strict⟩
      id (fun _ => .negZero) := by decide

/-! ## Special values -/

/-- An error bound says nothing about a result that is not finite: under a policy that
allows it, a NaN or an infinity meets every bound of every measure that is not bitwise. -/
theorem bound_silent_on_special (m : Measure) (hm : m.bitwise = false) (b : Nat) (e : Int) :
    accepts m b ⟨true, true⟩ e .nan = true ∧ accepts m b ⟨true, true⟩ e .posInf = true ∧
      accepts m b ⟨true, true⟩ e .negInf = true := by
  simp [accepts, hm]

/-- Under the strict policy none of them meets any bound. -/
theorem strict_rejects_special (m : Measure) (b : Nat) (e : Int) :
    accepts m b .strict e .nan = false ∧ accepts m b .strict e .posInf = false ∧
      accepts m b .strict e .negInf = false := by
  simp [accepts, Policy.strict]

/-- `-0` for an exact zero has error 0 under every measure that is not bitwise, whatever the
bound and the policy, and is rejected by `exactBits`. -/
theorem negZero_error_zero (m : Measure) (hm : m.bitwise = false) (b : Nat) (p : Policy) :
    accepts m b p 0 .negZero = true ∧ accepts .exactBits b p 0 .negZero = false := by
  cases m <;> simp_all [accepts, close, Measure.bitwise]

/-- `exactBits` rejects every result that is not finite, whatever the policy. -/
theorem exactBits_finite (b : Nat) (p : Policy) (e : Int) (r : Result)
    (h : accepts .exactBits b p e r = true) : r = .finite e := by
  cases r with
  | finite c =>
    have h' : close .exactBits b e c := of_decide_eq_true h
    simp only [close, Measure.unit, Measure.scale] at h'
    have : c = e := by omega
    rw [this]
  | _ => simp [accepts, Measure.bitwise] at h

/-! ### The ordered line: the reading in which an infinity is a point

`Evidentc.Backend.Relation.boundedUlps` measures a distance in steps on the ordered line of
bit patterns, on which each infinity is one step beyond the largest finite magnitude. The
same reading on a line of unit steps with a largest finite value: -/

namespace Line

/-- The largest finite value of the toy line. -/
def maxFinite : Int := 28

/-- The position of a result on the line; a NaN has none. -/
def key : Result → Option Int
  | .finite v => some v
  | .negZero => some 0
  | .posInf => some (maxFinite + 1)
  | .negInf => some (-(maxFinite + 1))
  | .nan => none

/-- Neither result is a NaN, and they are at most `n` steps apart. -/
def withinSteps (n : Nat) (a b : Result) : Bool :=
  match key a, key b with
  | some x, some y => decide ((x - y).natAbs ≤ n)
  | _, _ => false

/-- An infinity is accepted for an infinity at every bound, and for the largest finite value
at every bound of at least one step: the bound does not imply a finite result. -/
theorem accepts_inf (n : Nat) :
    withinSteps n .posInf .posInf = true ∧
      (1 ≤ n → withinSteps n (.finite maxFinite) .posInf = true) := by
  refine ⟨by simp [withinSteps, key], fun h => ?_⟩
  simp only [withinSteps, key, decide_eq_true_eq, maxFinite]
  omega

/-- A NaN is never accepted, not even for the same NaN: an exact relation on bits, which
accepts it, does not imply a bound in steps. -/
theorem rejects_nan (n : Nat) (r : Result) :
    withinSteps n .nan r = false ∧ withinSteps n r .nan = false := by
  cases r <;> simp [withinSteps, key]

/-- The two zeros are zero steps apart. -/
theorem signed_zeros : withinSteps 0 (.finite 0) .negZero = true := by decide

end Line

/-! ## The adapter to the assurance model

`Status` repeats `Evident.Verification.Assurance.Status` and its order. A guarantee is a
specification with a status and the names of the assumptions it rests on; a requirement is
a specification with a required status and the assumptions it allows. -/

/-- As `Evident.Verification.Assurance.Status`. -/
inductive Status where
  | proven
  | tested
  | assumed
  | unknown
  | refuted
  deriving DecidableEq, Repr

/-- As `Evident.Verification.Assurance.Status.ble`: `b` is at least as strong as `a`. -/
def Status.ble : Status → Status → Bool
  | .refuted, _ => true
  | .unknown, .refuted => false
  | .unknown, _ => true
  | .tested, .tested => true
  | .tested, .proven => true
  | .assumed, .assumed => true
  | .assumed, .proven => true
  | .proven, .proven => true
  | _, _ => false

structure Guarantee where
  spec : Spec
  status : Status
  assumptions : List String
  deriving Repr

structure Requirement where
  spec : Spec
  required : Status
  allowed : List String
  deriving Repr

/-- The guarantee meets the requirement: its status reaches the required one, it rests on no
assumption outside the allowed ones, and its specification implies the required one. The
three conditions are independent: no bound compensates for a status or an assumption. -/
def meets (k : Range) (g : Guarantee) (r : Requirement) : Bool :=
  r.required.ble g.status && g.assumptions.all (r.allowed.contains ·) &&
    impliesBy rules k g.spec r.spec

/-- What a guarantee with assumptions says: when its assumptions hold (under `env`, the
meaning of the names), its specification holds. -/
def Guarantee.Sound (g : Guarantee) (env : String → Prop) (exact : Int → Int)
    (impl : Int → Result) : Prop :=
  (∀ a ∈ g.assumptions, env a) → g.spec.Holds exact impl

/-- **Soundness of the adapter.** When the requirement's allowed assumptions hold, the
required specification holds. The fact `k` is a hypothesis here: it is taken as proven and
free of assumptions (the record says what a fact of lower status would need). -/
theorem meets_sound {k : Range} {g : Guarantee} {r : Requirement} (h : meets k g r = true)
    {env : String → Prop} {exact : Int → Int} {impl : Int → Result} (hk : k.Valid exact)
    (hg : g.Sound env exact impl) (hallowed : ∀ a ∈ r.allowed, env a) :
    r.spec.Holds exact impl := by
  simp only [meets, Bool.and_eq_true, List.all_eq_true] at h
  refine impliesBy_sound h.2 hk (hg fun a ha => hallowed a ?_)
  simpa using h.1.2 a ha

/-- **No promotion.** A tested guarantee never meets a requirement for a proof, whatever the
specifications, the bounds and the facts. -/
theorem meets_tested_not_proven (k : Range) (g : Guarantee) (r : Requirement)
    (hg : g.status = .tested) (hr : r.required = .proven) : meets k g r = false := by
  simp [meets, hg, hr, Status.ble]

/-- More generally, a requirement for a proof is met by a proven guarantee only. -/
theorem meets_proven_only {k : Range} {g : Guarantee} {r : Requirement}
    (hr : r.required = .proven) (h : meets k g r = true) : g.status = .proven := by
  simp only [meets, Bool.and_eq_true, hr] at h
  have := h.1.1
  cases hs : g.status <;> simp_all [Status.ble]

/-- An assumption that the requirement does not allow is refused, whatever the rest. -/
theorem meets_assumption_not_allowed (k : Range) (g : Guarantee) (r : Requirement) (a : String)
    (ha : a ∈ g.assumptions) (hr : a ∉ r.allowed) : meets k g r = false := by
  have : (g.assumptions.all (r.allowed.contains ·)) = false := by
    rw [List.all_eq_false]
    exact ⟨a, ha, by simpa using hr⟩
  unfold meets
  rw [this]
  simp

/-- **Why assumptions may not be crossed.** A guarantee under an assumption that is false is
sound (it promises nothing), with the same specification as the requirement, which allows no
assumption; the specification does not hold. Dropping the assumption check would accept it. -/
theorem assumption_crossing_unsound :
    let s : Spec := ⟨.absolute, 0, .interval 0 0, .strict⟩
    let g : Guarantee := ⟨s, .proven, ["A"]⟩
    let r : Requirement := ⟨s, .proven, []⟩
    let impl : Int → Result := fun _ => .finite 5
    g.Sound (fun _ => False) id impl ∧ ¬ r.spec.Holds id impl ∧
      impliesBy rules .none g.spec r.spec = true ∧ meets .none g r = false := by
  refine ⟨fun h => absurd (h "A" (by simp)) id, by decide, by decide, by decide⟩

/-- A measured maximum (a sample) of status `proven` on its sample still does not meet a
requirement over an interval: the two barriers, domain and status, are independent. -/
theorem meets_sample_not_interval (k : Range) (g : Guarantee) (r : Requirement)
    (xs : List Int) (lo hi : Int) (hg : g.spec.domain = .sample xs)
    (hr : r.spec.domain = .interval lo hi) : meets k g r = false := by
  have h := measured_never_implies_bound_by_rules k g.spec.measure r.spec.measure g.spec.bound
    r.spec.bound g.spec.policy r.spec.policy xs lo hi
  have hgs : g.spec = ⟨g.spec.measure, g.spec.bound, .sample xs, g.spec.policy⟩ := by
    rw [← hg]
  have hrs : r.spec = ⟨r.spec.measure, r.spec.bound, .interval lo hi, r.spec.policy⟩ := by
    rw [← hr]
  rw [← hgs, ← hrs] at h
  simp [meets, h]

/-! ## Design A: opaque ids and one rule per pair

The assurance model as it is: a claim has an id and a status, and a conclusion derived from
premises has the weakest of their statuses (`Evident.Verification.Assurance.derive`,
reduced here to what the argument needs). The step from 1 ULP to 2 ULP is a derived claim. -/

namespace DesignA

structure Claim where
  id : String
  status : Status
  premises : List String
  deriving Repr

/-- The conclusion `id` from one premise: its status is the premise's. -/
def derive (id : String) (p : Claim) : Claim := ⟨id, p.status, [p.id]⟩

def oneUlp : Claim := ⟨"error_le_1ulp", .proven, []⟩
def twoUlp : Claim := ⟨"error_le_2ulp", .proven, []⟩

/-- The intended rule: 2 ULP from 1 ULP. It is accepted. -/
example : (derive "error_le_2ulp" oneUlp).status = .proven := rfl

/-- **Nothing checks the rule.** The converse rule, 1 ULP from 2 ULP, is accepted in the same
way and yields a `proven` claim, although it is false (`refused_smaller_bound`): an id says
nothing that the derivation could check. A rule is sound only when a theorem that is named
as a premise backs it. -/
theorem converse_rule_accepted : (derive "error_le_1ulp" twoUlp).status = .proven := rfl

/-- The rules to write by hand for a list of bounds: one for every pair with `b < b'`. -/
def rulesFor (bounds : List Nat) : List (Nat × Nat) :=
  bounds.flatMap fun b => (bounds.filter (b < ·)).map fun b' => (b, b')

-- Four bounds of one measure need six rules, for each subject, domain and policy; chaining
-- adjacent bounds needs three and a derivation of depth up to three.
#guard (rulesFor [1, 2, 3, 4]).length = 6
#guard (rulesFor [1, 2, 3, 4, 5, 6, 7, 8]).length = 28

end DesignA

/-! ## Axioms -/

#print axioms Spec.implies_sound
#print axioms bound_le_implies
#print axioms impliesBy_sound
#print axioms impliesVia_sound
#print axioms ulp_mul_four_le
#print axioms meets_sound
#print axioms meets_tested_not_proven
#print axioms meets_proven_only
#print axioms meets_assumption_not_allowed
#print axioms meets_sample_not_interval
#print axioms assumption_crossing_unsound
#print axioms measured_never_implies_bound
#print axioms measured_never_implies_bound_by_rules
#print axioms refused_smaller_bound
#print axioms refused_ulpExact_to_ulpComputed
#print axioms refused_ulpComputed_to_ulpExact
#print axioms refused_ulpExact_to_twice_ulpComputed
#print axioms refused_abs_to_rel_at_zero
#print axioms refused_abs_to_rel
#print axioms refused_rel_to_abs_unbounded
#print axioms refused_rel_to_abs
#print axioms refused_ulp_to_rel_subnormal
#print axioms refused_measured_as_bound
#print axioms refused_wider_domain
#print axioms refused_laxer_policy
#print axioms refused_laxer_policy_inf
#print axioms refused_value_as_bits
#print axioms bound_silent_on_special
#print axioms strict_rejects_special
#print axioms negZero_error_zero
#print axioms exactBits_finite
#print axioms Line.accepts_inf
#print axioms Line.rejects_nan
#print axioms DesignA.converse_rule_accepted

end QuantitativeRequirements
