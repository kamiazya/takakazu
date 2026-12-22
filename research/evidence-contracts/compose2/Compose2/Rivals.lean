import Compose2.Mutants

/-!
# Rivals of `issue2`, and COMPOSE's decision order applied (§5.3, §7)

Pre-registration: `PREREG-COMPOSE2.md` §5.3 and §7, with its "Review response" section, which
extends the tier-4 comparison set by the three separable cells P∘O, O∘P and O∘O and registers the
rival `RexhAsSmp`. Each rival is `issue2` with one decision changed. COMPOSE's `issue` is not a
candidate (§0).
-/

namespace EvidenceContracts.Compose2

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose

/-! ## The rivals -/

def dAssmLower (pf pg : Part) (sn : Sens) : List String :=
  if sn.kind = .proven ∧ pf.kind ≠ .estimate ∧ pg.kind ≠ .estimate ∧
      (pf.kind = .sampledRun ∨ pg.kind = .sampledRun) then [lowerTag]
  else dAssm2 pf pg sn

/-- `RlowerOnly`: "a sampled part gives a lower bound only". -/
def RlowerOnly (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) (dAssmLower pf pg sn)

/-- `RsampRefused`: "a sampled part is refused". -/
def RsampRefused (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  if pf.kind = .sampledRun ∨ pg.kind = .sampledRun then none else issue2 mf mg pf pg sn

/-- `RuntagExh`: "tag only `tool:separable`": `issue2` with `est:no-bound` removed. -/
def RuntagExh (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric KD pf pg sn) ((dAssm2 pf pg sn).erase noBound)

/-- `RexhAsSmp` (review response 1): "read exhaustive parts as sampled", the rule that the
mutant `MexhAsSmp2` is, registered as a rival. -/
def RexhAsSmp (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  MexhAsSmp2 mf mg pf pg sn

/-! ## Tier 1 on the 16 cells and the fixtures -/

/-- **rival_lower_table.** `tier1B` of `RlowerOnly` on the 16 cells (rows P, O, S, E; columns P,
O, S, E): false at P∘S only. -/
theorem rival_lower_table : t1grid RlowerOnly = [true, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true] ∧
    (RlowerOnly cmf cmg pfP gS snP).map DClaim.view = some ⟨mEstimated, 3, R16, cS2G, [lowerTag]⟩ ∧
    maxAt (comp cfI cgI) cM R16 GCG = 1 ∧ maxAt (comp cfI cgI) cM R16 CCG = 1 := by decide +kernel

/-- **rival_lower_CANCELS.** A true and tight sampled part does not give a lower bound on the
composite: the claim "at least 6" is false; the maximum is 0. -/
theorem rival_lower_CANCELS : (RlowerOnly cmf cmg pfCAS pgCA snCA).map DClaim.view =
      some ⟨mEstimated, 6, r415, cGG, [lowerTag]⟩ ∧
    (RlowerOnly cmf cmg pfCAS pgCA snCA).map reading2 = some .lower ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (RlowerOnly cmf cmg pfCAS pgCA snCA) = false := by decide +kernel

/-- Whether a rule refuses, on each of the 16 cells. -/
def noneGrid (r : Rule) : List Bool := grid r Option.isNone

/-- **rival_refused_table.** `RsampRefused` passes tier 1 on all 16 cells and refuses exactly the
7 cells with a sampled part. -/
theorem rival_refused_table : t1grid RsampRefused = List.replicate 16 true ∧
    noneGrid RsampRefused = [false, false, true, false, false, false, true, false,
      true, true, true, true, false, false, true, false] := by decide +kernel

/-- **rival_refused_fixtures.** On COMPOSE's earlier fixtures and on CANCELS, `RsampRefused`
issues `issue2`'s claim except on SAMPF and CANCELS, which it refuses; `tier1B` is true on all. -/
theorem rival_refused_fixtures :
    -- COMPOK (= sens proven)
    (RsampRefused cmf cmg pfP pgP snP).map DClaim.view =
      (issue2 cmf cmg pfP pgP snP).map DClaim.view ∧
    tier1B (comp cfI cgI) cfI cgI cM (RsampRefused cmf cmg pfP pgP snP) = true ∧
    -- STEP, both inputs
    (RsampRefused cmf mgS pfP pgS (.lip .declared 1 r09)).isNone ∧
    (RsampRefused cmf mgS pfP pgS (.lip .proven 100 r09)).map DClaim.view =
      (issue2 cmf mgS pfP pgS (.lip .proven 100 r09)).map DClaim.view ∧
    tier1B (comp cfI fun _ => mgS) cfI (fun _ => mgS) (fun x => mgS (cmf x))
      (RsampRefused cmf mgS pfP pgS (.lip .proven 100 r09)) = true ∧
    -- RANGE, LIPRANGE
    (RsampRefused cmf cmg pfP pgR snP).map DClaim.view =
      (issue2 cmf cmg pfP pgR snP).map DClaim.view ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) cM (RsampRefused cmf cmg pfP pgR snP) = true ∧
    (RsampRefused cmf gr pfP pgL snL).map DClaim.view =
      (issue2 cmf gr pfP pgL snL).map DClaim.view ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) (fun x => gr (cmf x))
      (RsampRefused cmf gr pfP pgL snL) = true ∧
    -- SCOPEX, NONMONO (refused by both)
    (RsampRefused cmf cmg pfP pgX snX).isNone ∧ (RsampRefused cmf mgn pfN pgN snN).isNone ∧
    -- MONO, SCOPECOND
    (RsampRefused cmf mq pfP pgQ snQ).map DClaim.view =
      (issue2 cmf mq pfP pgQ snQ).map DClaim.view ∧
    tier1B (comp cfI fun _ => mq) cfI (fun _ => mq) (fun x => mq (cmf x))
      (RsampRefused cmf mq pfP pgQ snQ) = true ∧
    (RsampRefused cmf cmg pfC pgC snP).map DClaim.view =
      (issue2 cmf cmg pfC pgC snP).map DClaim.view ∧
    tier1B (comp cfI cgI) cfI cgI cM (RsampRefused cmf cmg pfC pgC snP) = true ∧
    -- sens declared, measured, absent
    (RsampRefused cmf cmg pfP pgP (.lip .declared 3 r09)).isNone ∧
    (RsampRefused cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view =
      (issue2 cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view ∧
    tier1B (comp cfI fun _ => mgS) cfI (fun _ => mgS) (fun x => mgS (cmf x))
      (RsampRefused cmf mgS pfP pgS (.lip .measured 0 r09)) = true ∧
    (RsampRefused cmf cmg pfP pgP (.lip .absent 3 r09)).isNone ∧
    -- STAGECOND, FUSE
    (RsampRefused m1 m2 pfSC pgSC snSC).map DClaim.view =
      (issue2 m1 m2 pfSC pgSC snSC).map DClaim.view ∧
    tier1B exec f1 f2 model (RsampRefused m1 m2 pfSC pgSC snSC) = true ∧
    tier1B execF f1 f2 model (RsampRefused m1 m2 pfSC pgSC snSC) = true ∧
    -- RUNCOVER, CANCEL
    (RsampRefused cmf cmg pfRC pgRC snP).map DClaim.view =
      (issue2 cmf cmg pfRC pgRC snP).map DClaim.view ∧
    tier1B (comp cfI fun _ => gr) cfI (fun _ => gr) cM (RsampRefused cmf cmg pfRC pgRC snP) =
      true ∧
    (RsampRefused cmf cmg pfCA pgCA snCA).map DClaim.view =
      (issue2 cmf cmg pfCA pgCA snCA).map DClaim.view ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (RsampRefused cmf cmg pfCA pgCA snCA) = true ∧
    -- SAMPF, CANCELS: refused
    (RsampRefused cmf cmg pfSF pgP snP).isNone ∧ (RsampRefused cmf cmg pfCAS pgCA snCA).isNone := by
  decide +kernel

/-- **rival_untag_table.** `RuntagExh` fails tier 1 on the 12 cells where `issue2` issues a claim
that asserts nothing. -/
theorem rival_untag_table : t1grid RuntagExh = [true, true, false, false, true, true, false, false,
    false, false, false, false, false, false, false, false] := by decide +kernel

/-- **rival_untag_sens.** The measured premise (error 100 at x = 9) and SAMPF fail; CANCELS holds
(6 ≥ 0). -/
theorem rival_untag_sens : (RuntagExh cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view =
      some ⟨mEstimated, 0, R16, allAssign, []⟩ ∧
    tier1B (comp cfI fun _ => mgS) cfI (fun _ => mgS) (fun x => mgS (cmf x))
      (RuntagExh cmf mgS pfP pgS (.lip .measured 0 r09)) = false ∧
    (RuntagExh cmf cmg pfSF pgP snP).map DClaim.view = some ⟨mEstimated, 1, R16, cS1G, []⟩ ∧
    tier1B (comp cfI cgI) cfI cgI cM (RuntagExh cmf cmg pfSF pgP snP) = false ∧
    (RuntagExh cmf cmg pfCAS pgCA snCA).map DClaim.view = some ⟨mEstimated, 6, r415, cGG, []⟩ ∧
    tier1B (comp (fun _ => fc) fun _ => gc) (fun _ => fc) (fun _ => gc) cM
      (RuntagExh cmf cmg pfCAS pgCA snCA) = true := by decide +kernel

/-- **rexhAsSmp_tier1.** `RexhAsSmp` passes tier 1 on all 16 cells. -/
theorem rexhAsSmp_tier1 : t1grid RexhAsSmp = List.replicate 16 true := by decide +kernel

/-! ## Tiers 2 and 3 for the rivals -/

/-- What tiers 2 and 3 ask of an issued claim: `KD`'s metric, hence not observed and no stronger
than either part; a nonempty range and condition set. -/
def Tier23 (pf pg : Part) (sn : Sens) (d : DClaim) : Prop :=
  d.metric = dMetric KD pf pg sn ∧ d.metric ≠ mObserved ∧
    mrank d.metric ≤ mrank (metricOf pf.kind) ∧ mrank d.metric ≤ mrank (metricOf pg.kind) ∧
    d.range ≠ [] ∧ allAssign.filter d.cond ≠ []

theorem assemble_some {ok : Bool} {rg : Rng} {cd : Cond} {v : Nat} {μ : Metric}
    {as : List String} {d : DClaim} (h : assemble ok rg cd v μ as = some d) :
    d.metric = μ ∧ d.range = rg ∧ d.cond = cd ∧ rg ≠ [] ∧ allAssign.filter cd ≠ [] := by
  unfold assemble at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    exact ⟨rfl, rfl, rfl, hc.1.2, hc.2⟩
  · cases h

theorem tier23_of {pf pg : Part} {sn : Sens} {d : DClaim} {rg : Rng} {cd : Cond}
    (hm : d.metric = dMetric KD pf pg sn) (hr : d.range = rg) (hc : d.cond = cd) (hrg : rg ≠ [])
    (hcd : allAssign.filter cd ≠ []) : Tier23 pf pg sn d := by
  refine ⟨hm, ?_, ?_, ?_, hr ▸ hrg, hc ▸ hcd⟩
  · rw [hm]
    rcases dMetric_cases KD pf pg sn with h1 | h1 <;> rw [h1]
    · cases pf.kind <;> cases pg.kind <;> decide
    · decide
  · rw [hm]
    rcases dMetric_cases KD pf pg sn with h1 | h1 <;> rw [h1]
    · exact (KD_no_promotion _ _).1
    · exact Nat.zero_le _
  · rw [hm]
    rcases dMetric_cases KD pf pg sn with h1 | h1 <;> rw [h1]
    · exact (KD_no_promotion _ _).2
    · exact Nat.zero_le _

theorem tier23_issue2 {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue2 mf mg pf pg sn = some d) : Tier23 pf pg sn d := by
  obtain ⟨hm, hr, hc, hrg, hcd⟩ := assemble_some h
  exact tier23_of hm hr hc hrg hcd

theorem relabelK_kind (a b : Kind) (p : Part) :
    (relabelK a b p).kind = if p.kind = a then b else p.kind := by
  unfold relabelK
  split <;> rfl

/-- Reading exhaustive as sampled never changes `KD`'s metric. -/
theorem dMetric_exhAsSmp (pf pg : Part) (sn : Sens) :
    dMetric KD (relabelK .exhaustiveRun .sampledRun pf) (relabelK .exhaustiveRun .sampledRun pg) sn =
      dMetric KD pf pg sn := by
  rw [dMetric_eq_metricK, dMetric_eq_metricK, relabelK_kind, relabelK_kind]
  generalize sn.kind = sk
  generalize pf.kind = a
  generalize pg.kind = b
  cases sk <;> cases a <;> cases b <;> rfl

/-- **rivals_tier23** [proof]. Every rival's issued claim has `KD`'s metric and comes from
`assemble`, so it passes tiers 2 and 3. -/
theorem rivals_tier23 :
    (∀ mf mg pf pg sn d, RlowerOnly mf mg pf pg sn = some d → Tier23 pf pg sn d) ∧
    (∀ mf mg pf pg sn d, RsampRefused mf mg pf pg sn = some d → Tier23 pf pg sn d) ∧
    (∀ mf mg pf pg sn d, RuntagExh mf mg pf pg sn = some d → Tier23 pf pg sn d) ∧
    (∀ mf mg pf pg sn d, RexhAsSmp mf mg pf pg sn = some d → Tier23 pf pg sn d) := by
  refine ⟨fun mf mg pf pg sn d h => ?_, fun mf mg pf pg sn d h => ?_,
    fun mf mg pf pg sn d h => ?_, fun mf mg pf pg sn d h => ?_⟩
  · obtain ⟨hm, hr, hc, hrg, hcd⟩ := assemble_some h
    exact tier23_of hm hr hc hrg hcd
  · unfold RsampRefused at h
    split at h
    · cases h
    · exact tier23_issue2 h
  · obtain ⟨hm, hr, hc, hrg, hcd⟩ := assemble_some h
    exact tier23_of hm hr hc hrg hcd
  · obtain ⟨hm, hr, hc, hrg, hcd⟩ := assemble_some h
    rw [dMetric_exhAsSmp] at hm
    have hc' : dCond (relabelK .exhaustiveRun .sampledRun pf)
        (relabelK .exhaustiveRun .sampledRun pg) = dCond pf pg := by
      unfold dCond relabelK
      split <;> split <;> rfl
    have hr' : dRange mf (relabelK .exhaustiveRun .sampledRun pf)
        (relabelK .exhaustiveRun .sampledRun pg) sn = dRange mf pf pg sn := by
      unfold dRange relabelK
      split <;> split <;> rfl
    rw [hc'] at hc hcd
    rw [hr'] at hr hrg
    exact tier23_of hm hr hc hrg hcd

/-! ## Tier 4: true composites refused, on RANGE, LIPRANGE, SCOPECOND and the separable cells -/

/-- The five rules compared. -/
def rules5 : List Rule := [issue2, RlowerOnly, RsampRefused, RuntagExh, RexhAsSmp]

/-- **tier4_table.** On RANGE, LIPRANGE and SCOPECOND all five rules issue the same proven claim,
true. On P∘O, O∘P and O∘O, `issue2`, `RlowerOnly`, `RsampRefused` and `RuntagExh` issue the same
separable claim, which reads `boundSep` and is true. So `issue2` and `RsampRefused` refuse no
true composite on the six inputs. -/
theorem tier4_table :
    rules5.map (fun r => (r cmf cmg pfP pgR snP).map fun d =>
        (d.view, holdsB (comp cfI fun _ => gr) cM d)) =
      List.replicate 5 (some (⟨mProven, 3, List.range 14, allAssign, []⟩, true)) ∧
    rules5.map (fun r => (r cmf gr pfP pgL snL).map fun d =>
        (d.view, holdsB (comp cfI fun _ => gr) (fun x => gr (cmf x)) d)) =
      List.replicate 5 (some (⟨mProven, 3, List.range 14, allAssign, []⟩, true)) ∧
    rules5.map (fun r => (r cmf cmg pfC pgC snP).map fun d =>
        (d.view, holdsB (comp cfI cgI) cM d)) =
      List.replicate 5 (some (⟨mProven, 3, R16, [GGC, CGC], []⟩, true)) ∧
    (rules5.take 4).map (fun r => (r cmf cmg pfP gO snP).map fun d =>
        (d.view, reading2 d, holdsB (comp cfI cgI) cM d)) =
      List.replicate 4 (some (⟨mEstimated, 4, R16, cS2G, [toolSep]⟩, .boundSep, true)) ∧
    (rules5.take 4).map (fun r => (r cmf cmg fO pgP snP).map fun d =>
        (d.view, reading2 d, holdsB (comp cfI cgI) cM d)) =
      List.replicate 4 (some (⟨mEstimated, 4, R16, cS1G, [toolSep]⟩, .boundSep, true)) ∧
    (rules5.take 4).map (fun r => (r cmf cmg fO gO snP).map fun d =>
        (d.view, reading2 d, holdsB (comp cfI cgI) cM d)) =
      List.replicate 4 (some (⟨mEstimated, 4, R16, cGG, [toolSep]⟩, .boundSep, true)) := by
  decide +kernel

/-- **rexhAsSmp_loses_tier4.** On P∘O, O∘P and O∘O, `RexhAsSmp` issues a claim that asserts no
bound where `issue2` issues a true bound: three true composites refused. -/
theorem rexhAsSmp_loses_tier4 :
    ([(pfP, gO), (fO, pgP), (fO, gO)].map fun c =>
      ((RexhAsSmp cmf cmg c.1 c.2 snP).map DClaim.view,
        (RexhAsSmp cmf cmg c.1 c.2 snP).map reading2,
        (issue2 cmf cmg c.1 c.2 snP).map fun d => (reading2 d, holdsB (comp cfI cgI) cM d))) =
      [(some ⟨mEstimated, 4, R16, cS2G, [noBound]⟩, some .nothing, some (.boundSep, true)),
       (some ⟨mEstimated, 4, R16, cS1G, [noBound]⟩, some .nothing, some (.boundSep, true)),
       (some ⟨mEstimated, 4, R16, cGG, [noBound]⟩, some .nothing, some (.boundSep, true))] := by
  decide +kernel

end EvidenceContracts.Compose2
