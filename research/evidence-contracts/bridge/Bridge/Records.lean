import Compose2
import Location.Subject

/-!
# Recorded parts, levels, the computed condition set, record truth (§3.1–§3.3; §6's Q1 universals)

Pre-registration: `PREREG-BRIDGE.md` §3.1–§3.3 and §6, with its "Review response" section. A
recorded part (`RPart`) is COMPOSE's `Part` without its condition set, with the execution record
it came from. `piecesB` computes, at a level of LOCATION's ladder, the parts that record yields;
`condsOf` is the union of their condition sets; `issueB` is COMPOSE2's `issue2` on every pair of
pieces. COMPOSE2's `issue2` is used unchanged.

The registration names the record field of `RPart` `rec`. A structure field `rec` clashes with the
recursor `RPart.rec` that Lean declares for every structure ("constant has already been declared"),
so the field is `record` (a forced rename, reported as a deviation).
-/

namespace EvidenceContracts.Bridge

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose
  EvidenceContracts.Compose2

/-! ## Recorded parts (§3.1) -/

/-- A proof's explicit scope over its stage's location. -/
inductive PScope where
  | all
  | only (l : Loc)
  deriving DecidableEq, Repr

/-- What the run behind a part recorded about itself: LOCATION's `MRec` fields that locate it. -/
structure XRec where
  /-- The environment summary (today's row; LOCATION's L0). -/
  summary : Loc
  /-- The per-stage location record of the run; `none` = missing. -/
  stages : Option Assign
  /-- The executed stage text against the part's subject; `none` = not recorded. -/
  ident : Option Rel
  deriving DecidableEq, Repr

/-- COMPOSE's `Part` without its condition set, with the record it came from. -/
structure RPart where
  kind : Kind
  value : Nat
  range : Rng
  record : XRec
  /-- Read only when `kind = .proof`. -/
  scope : PScope
  /-- The declared condition set; read only by `declPart`. -/
  decl : Cond

def declPart (p : RPart) : Part := ⟨p.kind, p.value, p.range, p.decl⟩

/-! ## Levels, pieces, `condsOf` (§3.2) -/

inductive Lvl where
  /-- The summary only. -/
  | L0
  /-- The exact per-stage assignment. -/
  | L1
  /-- Agreement on a dependency set. -/
  | L2 (D : List Stage)
  /-- L2 plus transfers `(src, dst, δ)` of the part's stage. -/
  | L3 (D : List Stage) (T : List (Loc × Loc × Nat))

/-- LOCATION's carry table as a gate: proofs carry along every relation, runs along bytes only. -/
def gateId (k : Kind) : Option Rel → Bool
  | none => false
  | some r => carryRule k r == .yes

def scopeCond (s : Stage) : PScope → Cond
  | .all => allC
  | .only l => cyl s l

def mk (p : RPart) (v : Nat) (c : Cond) : Part := ⟨p.kind, v, p.range, c⟩

/-- The parts a record yields at a level: zero, one, or (L3) one per usable transfer more. -/
def piecesB (s : Stage) (L : Lvl) (p : RPart) : List Part :=
  if gateId p.kind p.record.ident = false then [] else
  if p.kind = .proof then [mk p p.value (scopeCond s p.scope)] else
  match L, p.record.stages with
  | .L0, _ => [mk p p.value (cyl s p.record.summary)]
  | _, none => []
  | .L1, some ρ => [mk p p.value (fun σ => σ == ρ)]
  | .L2 D, some ρ => [mk p p.value (fun σ => agree D σ ρ)]
  | .L3 D T, some ρ => mk p p.value (fun σ => agree D σ ρ) ::
      (if boundKind p.kind then
        (T.filter fun t => t.1 == ρ.at s).map fun t =>
          mk p (p.value + t.2.2) (fun σ => σ.at s == t.2.1 && agree (D.erase s) σ ρ)
      else [])

/-- **The computed condition set** of a part. -/
def condsOf (s : Stage) (L : Lvl) (p : RPart) : Cond := fun σ => (piecesB s L p).any (·.cond σ)

/-- **The computed composite**: `issue2` on every pair of pieces. -/
def issueB (mf mg : Nat → Nat) (Lf Lg : Lvl) (rf rg : RPart) (sn : Sens) : List DClaim :=
  (piecesB .s1 Lf rf).flatMap fun pf =>
    (piecesB .s2 Lg rg).filterMap fun pg => issue2 mf mg pf pg sn

/-! ## Record truth and level data (§3.3) -/

/-- `g`'s implementation indexed by the executed text: the subject `tA` runs COMPOSE's `cgI`;
every other text runs exactly at both locations. Not order-invariant (`truthB_NORMG`). -/
def gT (t : Text) : Loc → Nat → Nat := if t = tA then cgI else fun _ => cgI .cpu

/-- `f`'s implementation, the same for every text. -/
def fT (_ : Text) : Loc → Nat → Nat := cfI

/-- The mirror stage of `L0_unsound_any_summary2`: exact at gpu, error 1 at cpu. -/
def ggI : Loc → Nat → Nat
  | .gpu, y => 3 * y
  | .cpu, y => 3 * y + y % 2

def IdHolds : Option Rel → Text → Text → Prop
  | none, _, _ => True
  | some .byte, t, t₀ => byteEq t t₀
  | some .norm, t, t₀ => normEq t t₀
  | some .sem, t, t₀ => semEq t t₀

/-- The record states true facts about some run of some text, and a proof is sound for the
subject at every location of its scope. -/
def RecTrue (impl : Text → Loc → Nat → Nat) (m : Nat → Nat) (s : Stage) (t₀ : Text)
    (sum : Run → Loc) (p : RPart) : Prop :=
  if p.kind = .proof then
    ∀ σ, scopeCond s p.scope σ = true → BoundOn (impl t₀ (σ.at s)) m p.range p.value
  else ∃ (ρ : Run) (t : Text), p.record.summary = sum ρ ∧
    (p.record.stages = none ∨ p.record.stages = some ρ.actual) ∧ IdHolds p.record.ident t t₀ ∧
    (p.kind = .exhaustiveRun → ExhTrue (impl t) m (ρ.actual.at s) p.range p.value) ∧
    (p.kind = .sampledRun → ∃ P : Rng, (∀ x ∈ P, x ∈ p.range) ∧
       p.value = lmax (P.map fun x => dist (impl t (ρ.actual.at s) x) (m x)))

def TrOK (impl : Text → Loc → Nat → Nat) (t₀ : Text) (X : Rng) (T : List (Loc × Loc × Nat)) :
    Prop :=
  ∀ e ∈ T, ∀ x ∈ X, dist (impl t₀ e.1 x) (impl t₀ e.2.1 x) ≤ e.2.2

/-- The level's declared data are proved for this part. L0 has no data that could be. -/
def LvlOK (impl : Text → Loc → Nat → Nat) (t₀ : Text) (s : Stage) (p : RPart) : Lvl → Prop
  | .L0 => False
  | .L1 => True
  | .L2 D => s ∈ D
  | .L3 D T => s ∈ D ∧ TrOK impl t₀ p.range T

/-- B1's premise for one part: the record passes the gate, a proof declares its scope's set, and
a run has a per-stage record whose cylinder at its stage is the declared set. -/
def CompleteRec (s : Stage) (p : RPart) : Prop :=
  gateId p.kind p.record.ident = true ∧
  (p.kind = .proof → p.decl = scopeCond s p.scope) ∧
  (p.kind ≠ .proof → ∃ ρ, p.record.stages = some ρ ∧ p.decl = cyl s (ρ.at s))

/-! ## Helpers -/

theorem gateId_true {k : Kind} {i : Option Rel} (h : gateId k i = true) :
    ∃ r, i = some r ∧ (k = .proof ∨ r = .byte) := by
  cases i with
  | none => simp [gateId] at h
  | some r =>
    refine ⟨r, rfl, ?_⟩
    revert h
    cases k <;> cases r <;> decide

theorem agree_at {D : List Stage} {σ ρ : Assign} {s : Stage} (h : agree D σ ρ = true)
    (hs : s ∈ D) : σ.at s = ρ.at s := by
  unfold agree at h
  exact beq_iff_eq.1 (List.all_eq_true.1 h s hs)

/-- Every piece, by the branch of `piecesB` that produced it. -/
theorem mem_pieces {s : Stage} {L : Lvl} {q : Part} {p : RPart} (h : q ∈ piecesB s L p) :
    gateId p.kind p.record.ident = true ∧ q.kind = p.kind ∧ q.range = p.range ∧
    ((p.kind = .proof ∧ q.value = p.value ∧ q.cond = scopeCond s p.scope) ∨
     (p.kind ≠ .proof ∧ L = .L0 ∧ q.value = p.value ∧ q.cond = cyl s p.record.summary) ∨
     (p.kind ≠ .proof ∧ ∃ ρ, p.record.stages = some ρ ∧
       ((L = .L1 ∧ q.value = p.value ∧ q.cond = fun σ => σ == ρ) ∨
        (∃ D, L = .L2 D ∧ q.value = p.value ∧ q.cond = fun σ => agree D σ ρ) ∨
        (∃ D T, L = .L3 D T ∧ q.value = p.value ∧ q.cond = fun σ => agree D σ ρ) ∨
        (∃ D T, L = .L3 D T ∧ boundKind p.kind = true ∧ ∃ t ∈ T, t.1 = ρ.at s ∧
          q.value = p.value + t.2.2 ∧
          q.cond = fun σ => σ.at s == t.2.1 && agree (D.erase s) σ ρ)))) := by
  unfold piecesB at h
  by_cases hg : gateId p.kind p.record.ident = false
  · rw [if_pos hg] at h
    simp at h
  rw [if_neg hg] at h
  have hg' : gateId p.kind p.record.ident = true := by simpa using hg
  by_cases hk : p.kind = .proof
  · rw [if_pos hk] at h
    rw [List.mem_singleton] at h
    subst h
    exact ⟨hg', rfl, rfl, .inl ⟨hk, rfl, rfl⟩⟩
  rw [if_neg hk] at h
  cases L with
  | L0 =>
    rw [List.mem_singleton] at h
    subst h
    exact ⟨hg', rfl, rfl, .inr (.inl ⟨hk, rfl, rfl, rfl⟩)⟩
  | L1 =>
    cases hs : p.record.stages with
    | none => simp [hs] at h
    | some ρ =>
      simp only [hs, List.mem_singleton] at h
      subst h
      exact ⟨hg', rfl, rfl, .inr (.inr ⟨hk, ρ, rfl, .inl ⟨rfl, rfl, rfl⟩⟩)⟩
  | L2 D =>
    cases hs : p.record.stages with
    | none => simp [hs] at h
    | some ρ =>
      simp only [hs, List.mem_singleton] at h
      subst h
      exact ⟨hg', rfl, rfl, .inr (.inr ⟨hk, ρ, rfl, .inr (.inl ⟨D, rfl, rfl, rfl⟩)⟩)⟩
  | L3 D T =>
    cases hs : p.record.stages with
    | none => simp [hs] at h
    | some ρ =>
      simp only [hs, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨hg', rfl, rfl, .inr (.inr ⟨hk, ρ, rfl, .inr (.inr (.inl ⟨D, T, rfl, rfl, rfl⟩))⟩)⟩
      · by_cases hb : boundKind p.kind = true
        · rw [if_pos hb] at h
          simp only [List.mem_map, List.mem_filter] at h
          obtain ⟨t, ⟨ht, htb⟩, rfl⟩ := h
          exact ⟨hg', rfl, rfl, .inr (.inr ⟨hk, ρ, rfl, .inr (.inr (.inr
            ⟨D, T, rfl, hb, t, ht, beq_iff_eq.1 htb, rfl, rfl⟩))⟩)⟩
        · rw [if_neg hb] at h
          simp at h

theorem mem_issueB {mf mg : Nat → Nat} {Lf Lg : Lvl} {rf rg : RPart} {sn : Sens} {d : DClaim} :
    d ∈ issueB mf mg Lf Lg rf rg sn ↔
      ∃ pf ∈ piecesB .s1 Lf rf, ∃ pg ∈ piecesB .s2 Lg rg, issue2 mf mg pf pg sn = some d := by
  unfold issueB
  simp only [List.mem_flatMap, List.mem_filterMap]

/-- At L0, L1 and L2 a record yields at most one piece. -/
theorem pieces_single {s : Stage} {L : Lvl} (hL : ∀ D T, L ≠ .L3 D T) (p : RPart) :
    piecesB s L p = [] ∨ ∃ q, piecesB s L p = [q] := by
  unfold piecesB
  split
  · exact .inl rfl
  split
  · exact .inr ⟨_, rfl⟩
  cases L with
  | L0 => exact .inr ⟨_, rfl⟩
  | L1 => cases p.record.stages <;> simp
  | L2 D => cases p.record.stages <;> simp
  | L3 D T => exact absurd rfl (hL D T)

theorem recTrue_proof {impl : Text → Loc → Nat → Nat} {m : Nat → Nat} {s : Stage} {t₀ : Text}
    {sum : Run → Loc} {p : RPart} (h : RecTrue impl m s t₀ sum p) (hk : p.kind = .proof) :
    ∀ σ, scopeCond s p.scope σ = true → BoundOn (impl t₀ (σ.at s)) m p.range p.value := by
  unfold RecTrue at h
  rw [if_pos hk] at h
  exact h

theorem recTrue_run {impl : Text → Loc → Nat → Nat} {m : Nat → Nat} {s : Stage} {t₀ : Text}
    {sum : Run → Loc} {p : RPart} (h : RecTrue impl m s t₀ sum p) (hk : p.kind ≠ .proof)
    (hid : p.record.ident = some .byte) (hx : p.kind = .exhaustiveRun) {ρ' : Assign}
    (hs : p.record.stages = some ρ') : BoundOn (impl t₀ (ρ'.at s)) m p.range p.value := by
  unfold RecTrue at h
  rw [if_neg hk] at h
  obtain ⟨ρ, t, -, hst, hi, he, -⟩ := h
  rw [hid] at hi
  have ht : t = t₀ := hi
  subst ht
  have hρ : ρ' = ρ.actual := by
    rcases hst with h1 | h1
    · rw [hs] at h1; cases h1
    · rw [hs] at h1; exact Option.some.inj h1
  rw [hρ]
  exact exh_bound (he hx)

/-- The per-piece bound at every level that `LvlOK` admits (L0 is not admitted). -/
theorem toPart_bound {impl : Text → Loc → Nat → Nat} {m : Nat → Nat} {s : Stage} {t₀ : Text}
    {sum : Run → Loc} {p : RPart} {L : Lvl} (hr : RecTrue impl m s t₀ sum p)
    (hl : LvlOK impl t₀ s p L) (hb : boundKind p.kind = true) :
    ∀ q ∈ piecesB s L p, ∀ σ, q.cond σ = true →
      BoundOn (impl t₀ (σ.at s)) m q.range q.value := by
  intro q hq σ hσ
  obtain ⟨hg, -, hrg, hc⟩ := mem_pieces hq
  rw [hrg]
  rcases hc with ⟨hp, hv, hc⟩ | ⟨hp, hL, hv, hc⟩ | ⟨hp, ρ, hs, hc⟩
  · rw [hv]
    rw [hc] at hσ
    exact recTrue_proof hr hp σ hσ
  · subst hL
    exact hl.elim
  · have hid : p.record.ident = some .byte := by
      obtain ⟨r, hr1, hr2⟩ := gateId_true hg
      rcases hr2 with hr2 | hr2
      · exact absurd hr2 hp
      · rw [hr1, hr2]
    have hex : p.kind = .exhaustiveRun := by
      revert hb hp
      cases p.kind <;> simp [boundKind]
    have hbase := recTrue_run hr hp hid hex hs
    rcases hc with ⟨hL, hv, hc⟩ | ⟨D, hL, hv, hc⟩ | ⟨D, T, hL, hv, hc⟩ |
        ⟨D, T, hL, -, t, ht, ht1, hv, hc⟩
    · rw [hc] at hσ
      have : σ = ρ := beq_iff_eq.1 hσ
      subst this
      rw [hv]
      exact hbase
    · subst hL
      rw [hc] at hσ
      rw [hv, agree_at hσ hl]
      exact hbase
    · subst hL
      rw [hc] at hσ
      rw [hv, agree_at hσ hl.1]
      exact hbase
    · subst hL
      rw [hc] at hσ
      simp only [Bool.and_eq_true, beq_iff_eq] at hσ
      rw [hv, hσ.1]
      intro x hx
      have h1 := hl.2 t ht x hx
      rw [ht1, dist_comm] at h1
      have h2 := hbase x hx
      have h3 := dist_triangle (impl t₀ t.2.1 x) (impl t₀ (ρ.at s) x) (m x)
      omega

theorem pieces_complete {s : Stage} {p : RPart} (h : CompleteRec s p) :
    piecesB s (.L2 [s]) p = [declPart p] := by
  obtain ⟨hg, hp, hr⟩ := h
  unfold piecesB
  rw [if_neg (by simp [hg])]
  by_cases hk : p.kind = .proof
  · rw [if_pos hk]
    unfold mk declPart
    rw [hp hk]
  · rw [if_neg hk]
    obtain ⟨ρ, hs, hd⟩ := hr hk
    simp only [hs]
    unfold mk declPart
    rw [hd]
    congr
    funext σ
    simp [agree, cyl]

/-! ## Q1 universals (§6) -/

/-- **issueB_cond_inter** ([proof], by definition). At L0, L1 and L2, every claim's condition set
is the intersection of the computed sets. -/
theorem issueB_cond_inter {mf mg : Nat → Nat} {Lf Lg : Lvl} {rf rg : RPart} {sn : Sens}
    (hf : ∀ D T, Lf ≠ .L3 D T) (hg : ∀ D T, Lg ≠ .L3 D T) :
    ∀ d ∈ issueB mf mg Lf Lg rf rg sn, ∀ σ,
      d.cond σ = true ↔ condsOf .s1 Lf rf σ = true ∧ condsOf .s2 Lg rg σ = true := by
  intro d hd σ
  obtain ⟨pf, hpf, pg, hpg, hi⟩ := mem_issueB.1 hd
  have hc := (issue2_some hi).2.2.1
  have ef : piecesB .s1 Lf rf = [pf] := by
    rcases pieces_single hf rf with h | ⟨q, h⟩
    · rw [h] at hpf; cases hpf
    · rw [h] at hpf ⊢; rw [List.mem_singleton] at hpf; rw [hpf]
  have eg : piecesB .s2 Lg rg = [pg] := by
    rcases pieces_single hg rg with h | ⟨q, h⟩
    · rw [h] at hpg; cases hpg
    · rw [h] at hpg ⊢; rw [List.mem_singleton] at hpg; rw [hpg]
  unfold condsOf
  rw [ef, eg, hc]
  simp [dCond]

/-- **issueB_cond_sub.** At every level, each claim's set lies in the intersection of the
computed sets. -/
theorem issueB_cond_sub {mf mg : Nat → Nat} {Lf Lg : Lvl} {rf rg : RPart} {sn : Sens}
    {d : DClaim} (hd : d ∈ issueB mf mg Lf Lg rf rg sn) {σ : Assign} (h : d.cond σ = true) :
    condsOf .s1 Lf rf σ = true ∧ condsOf .s2 Lg rg σ = true := by
  obtain ⟨pf, hpf, pg, hpg, hi⟩ := mem_issueB.1 hd
  rw [(issue2_some hi).2.2.1] at h
  simp only [dCond, Bool.and_eq_true] at h
  exact ⟨List.any_eq_true.2 ⟨pf, hpf, h.1⟩, List.any_eq_true.2 ⟨pg, hpg, h.2⟩⟩

/-- **bridge_eq_compose.** With complete records whose declared sets are the cylinders the
records give (a proof's: its scope's set), the computed composite at L2 `[s]` is COMPOSE2's
composite of the declared parts. -/
theorem bridge_eq_compose (mf mg : Nat → Nat) (rf rg : RPart) (sn : Sens)
    (hf : CompleteRec .s1 rf) (hg : CompleteRec .s2 rg) :
    issueB mf mg (.L2 [.s1]) (.L2 [.s2]) rf rg sn =
      (issue2 mf mg (declPart rf) (declPart rg) sn).toList := by
  unfold issueB
  rw [pieces_complete hf, pieces_complete hg]
  cases h : issue2 mf mg (declPart rf) (declPart rg) sn <;> simp [h]

/-- **pieces_gate** ([proof], by definition). A run piece exists only with byte identity; a proof
piece only with some identity record. -/
theorem pieces_gate {s : Stage} {L : Lvl} {p : RPart} (h : piecesB s L p ≠ []) :
    ∃ r, p.record.ident = some r ∧ (p.kind = .proof ∨ r = .byte) := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
  exact gateId_true (mem_pieces hq).1

/-- **missing_refused** ([proof], by definition). Above L0, a run part without its per-stage
record yields nothing. -/
theorem missing_refused {s : Stage} {L : Lvl} {p : RPart} (hk : p.kind ≠ .proof)
    (hs : p.record.stages = none) (hL : L ≠ .L0) : piecesB s L p = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro q hq
  rcases (mem_pieces hq).2.2.2 with ⟨hp, -⟩ | ⟨-, hL', -⟩ | ⟨-, ρ, hs', -⟩
  · exact hk hp
  · exact hL hL'
  · rw [hs] at hs'; cases hs'

/-- **proofAll_pieces** ([proof], by definition). A proof of scope `all` that passes the gate
yields exactly one piece, with condition set `allC`, at every level (P-ALL). -/
theorem proofAll_pieces {s : Stage} {L : Lvl} {p : RPart} (hk : p.kind = .proof)
    (hsc : p.scope = .all) (hg : gateId p.kind p.record.ident = true) :
    piecesB s L p = [mk p p.value allC] := by
  unfold piecesB
  rw [if_neg (by simp [hg]), if_pos hk, hsc]
  rfl

/-- **toPart_bound_L1.** -/
theorem toPart_bound_L1 {impl : Text → Loc → Nat → Nat} {m : Nat → Nat} {s : Stage} {t₀ : Text}
    {sum : Run → Loc} {p : RPart} (hr : RecTrue impl m s t₀ sum p)
    (hl : LvlOK impl t₀ s p .L1) (hb : boundKind p.kind = true) :
    ∀ q ∈ piecesB s .L1 p, ∀ σ, q.cond σ = true →
      BoundOn (impl t₀ (σ.at s)) m q.range q.value :=
  toPart_bound hr hl hb

/-- **toPart_bound_L2.** -/
theorem toPart_bound_L2 {impl : Text → Loc → Nat → Nat} {m : Nat → Nat} {s : Stage} {t₀ : Text}
    {sum : Run → Loc} {p : RPart} {D : List Stage} (hr : RecTrue impl m s t₀ sum p)
    (hl : LvlOK impl t₀ s p (.L2 D)) (hb : boundKind p.kind = true) :
    ∀ q ∈ piecesB s (.L2 D) p, ∀ σ, q.cond σ = true →
      BoundOn (impl t₀ (σ.at s)) m q.range q.value :=
  toPart_bound hr hl hb

/-- **toPart_bound_L3.** The transferred piece's bound comes from `TrOK` and `dist_triangle`. -/
theorem toPart_bound_L3 {impl : Text → Loc → Nat → Nat} {m : Nat → Nat} {s : Stage} {t₀ : Text}
    {sum : Run → Loc} {p : RPart} {D : List Stage} {T : List (Loc × Loc × Nat)}
    (hr : RecTrue impl m s t₀ sum p) (hl : LvlOK impl t₀ s p (.L3 D T))
    (hb : boundKind p.kind = true) :
    ∀ q ∈ piecesB s (.L3 D T) p, ∀ σ, q.cond σ = true →
      BoundOn (impl t₀ (σ.at s)) m q.range q.value :=
  toPart_bound hr hl hb

/-- **bridge_sound.** Under true records, proved level data, a valid premise, a bound reading and
`Separable`, every computed composite claim bounds the executed composite at every condition of
its set and every input of its range. `sum` is arbitrary: no level that `LvlOK` admits reads the
summary. -/
theorem bridge_sound {execC : Assign → Nat → Nat} {fImpl gImpl : Text → Loc → Nat → Nat}
    {mf mg : Nat → Nat} {Lf Lg : Lvl} {rf rg : RPart} {sn : Sens} {tf tg : Text}
    {sum : Run → Loc} {d : DClaim} (hd : d ∈ issueB mf mg Lf Lg rf rg sn)
    (hrf : RecTrue fImpl mf .s1 tf sum rf) (hrg : RecTrue gImpl mg .s2 tg sum rg)
    (hlf : LvlOK fImpl tf .s1 rf Lf) (hlg : LvlOK gImpl tg .s2 rg Lg) (hs : sn.Valid mg)
    (hr : reading2 d = .bound ∨ reading2 d = .boundSep)
    (hsep : Separable execC (fImpl tf) (gImpl tg) d) :
    ∀ σ, d.cond σ = true → ∀ x ∈ d.range, dist (execC σ x) (mg (mf x)) ≤ d.value := by
  obtain ⟨pf, hpf, pg, hpg, hi⟩ := mem_issueB.1 hd
  obtain ⟨hb, hbs, -, -, -⟩ := issue2_reading_table hi
  have hc : sn.kind = .proven ∧ boundKind pf.kind = true ∧ boundKind pg.kind = true := by
    rcases hr with hr | hr
    · obtain ⟨h1, h2, h3⟩ := hb.1 hr
      exact ⟨h3, by rw [h1]; rfl, by rw [h2]; rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := hbs.1 hr
      exact ⟨h1, h2, h3⟩
  have kf := (mem_pieces hpf).2.1
  have kg := (mem_pieces hpg).2.1
  have bf := toPart_bound hrf hlf (by rw [← kf]; exact hc.2.1) pf hpf
  have bg := toPart_bound hrg hlg (by rw [← kg]; exact hc.2.2) pg hpg
  exact measComp2_sound_under hi hsep bf bg hc.1 hs

/-! ## L0 for every summary function (§6) -/

/-- `f`'s record of the run ⟨gpu, GCG⟩ (s1 ran at cpu), with the summary `l`. -/
def fL0 (l : Loc) : RPart := ⟨.exhaustiveRun, 0, R16, ⟨l, some GCG, some .byte⟩, .all, allC⟩

/-- `g`'s record of the same run (s2 ran at gpu), with the summary `l`. -/
def gL0 (l : Loc) : RPart := ⟨.exhaustiveRun, 0, r09, ⟨l, some GCG, some .byte⟩, .all, allC⟩

theorem fL0_pieces (l : Loc) : piecesB .s1 .L0 (fL0 l) = [mk (fL0 l) 0 (cyl .s1 l)] := rfl
theorem gL0_pieces (l : Loc) : piecesB .s2 .L0 (gL0 l) = [mk (gL0 l) 0 (cyl .s2 l)] := rfl
theorem L0_exh_f : ExhTrue cfI cmf .cpu R16 0 := by decide +kernel
theorem L0_exh_g : ExhTrue ggI cmg .gpu r09 0 := by decide +kernel
theorem L0_fails_f : ¬ BoundOn (cfI .gpu) cmf R16 0 := by decide +kernel
theorem L0_fails_g : ¬ BoundOn (ggI .cpu) cmg r09 0 := by decide +kernel

/-- **L0_unsound_any_summary2.** For every summary function there is a part, `f` (stage `cfI`) or
`g` (the mirror `ggI`), recorded from the run ⟨gpu, GCG⟩ with its per-stage record kept, value 0,
and true of that run under `sum`, whose L0 piece fails `BoundOn` at some assignment of its set. -/
theorem L0_unsound_any_summary2 (sum : Run → Loc) :
    ∃ (s : Stage) (impl : Text → Loc → Nat → Nat) (m : Nat → Nat) (p : RPart),
      ((s = .s1 ∧ impl = (fun _ => cfI) ∧ m = cmf) ∨ (s = .s2 ∧ impl = (fun _ => ggI) ∧ m = cmg)) ∧
      p.kind = .exhaustiveRun ∧ p.value = 0 ∧ p.record.summary = sum ⟨.gpu, GCG⟩ ∧
      p.record.stages = some GCG ∧ RecTrue impl m s tA sum p ∧
      ∃ q ∈ piecesB s .L0 p, ∃ σ, q.cond σ = true ∧
        ¬ BoundOn (impl tA (σ.at s)) m q.range q.value := by
  cases hsum : sum ⟨.gpu, GCG⟩ with
  | gpu =>
    refine ⟨.s1, fun _ => cfI, cmf, fL0 .gpu, .inl ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_,
      mk (fL0 .gpu) 0 (cyl .s1 .gpu), ?_, GGG, rfl, L0_fails_f⟩
    · unfold RecTrue
      rw [if_neg (by decide)]
      exact ⟨⟨.gpu, GCG⟩, tA, hsum.symm, .inr rfl, rfl, fun _ => L0_exh_f,
        fun h => by simp [fL0] at h⟩
    · rw [fL0_pieces]
      exact List.mem_singleton_self _
  | cpu =>
    refine ⟨.s2, fun _ => ggI, cmg, gL0 .cpu, .inr ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_,
      mk (gL0 .cpu) 0 (cyl .s2 .cpu), ?_, CCC, rfl, L0_fails_g⟩
    · unfold RecTrue
      rw [if_neg (by decide)]
      exact ⟨⟨.gpu, GCG⟩, tA, hsum.symm, .inr rfl, rfl, fun _ => L0_exh_g,
        fun h => by simp [gL0] at h⟩
    · rw [gL0_pieces]
      exact List.mem_singleton_self _

/-! ## The chain of levels (§6) -/

/-- **condsOf_chain_L1_L2.** The registration states it with `s ∈ D`; it holds for every `D`. -/
theorem condsOf_chain_L1_L2 (s : Stage) (D : List Stage) (p : RPart) (σ : Assign) :
    condsOf s .L1 p σ = true → condsOf s (.L2 D) p σ = true := by
  unfold condsOf piecesB
  split
  · exact id
  split
  · exact id
  cases p.record.stages with
  | none => simp
  | some ρ =>
    simp only [List.any_cons, List.any_nil, Bool.or_false, mk]
    intro h
    rw [beq_iff_eq.1 h]
    exact agree_refl D ρ

/-- **condsOf_chain_L2_L3** (the same `D`, any transfers). -/
theorem condsOf_chain_L2_L3 (s : Stage) (D : List Stage) (T : List (Loc × Loc × Nat))
    (p : RPart) (σ : Assign) : condsOf s (.L2 D) p σ = true → condsOf s (.L3 D T) p σ = true := by
  unfold condsOf piecesB
  split
  · exact id
  split
  · exact id
  cases p.record.stages with
  | none => simp
  | some ρ =>
    simp only [List.any_cons, List.any_nil, Bool.or_false, mk]
    intro h
    rw [h, Bool.true_or]

/-- **L2_all_iff_L1.** With every stage depended on, L2 is L1. -/
theorem L2_all_iff_L1 (s : Stage) (p : RPart) : piecesB s (.L2 allStages) p = piecesB s .L1 p := by
  unfold piecesB
  split
  · rfl
  split
  · rfl
  cases p.record.stages with
  | none => rfl
  | some ρ =>
    simp only [mk]
    congr
    funext σ
    by_cases h : σ = ρ <;> simp [agree_all, h]

end EvidenceContracts.Bridge
