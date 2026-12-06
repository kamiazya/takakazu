import LifecycleCompose

/-!
Rejected control `commit-on-failure`: the obligation `forwards_commit` of `Layer.Order` for the
layer `Controls.commitOnFailure`, with the phases of the unmutated composite, cannot take the proof
of the unmutated composite (`compositeOrder`). check.sh requires this file to fail to elaborate,
with every error on the line marked `rejected:`. (In a structure instance with all three
obligations given the unmutated proofs, Lean reported only the error of the last field, so the
obligation is stated alone here.)
-/

open LifecycleCompose

theorem commitOnFailure_forwards_commit (P : HeatGrid.Params) :
    ∀ {x s cop x' ops o t}, (prod (heat P) pattern).Inv s → (Controls.commitOnFailure P).LInv (x, s) →
      (Controls.commitOnFailure P).plan (x, s) cop = .ok (x', ops, o) →
      fwdPhase ((heatPoints P).prod patPoints).toSteps route cop o = some (.committed t) →
      ((heatPoints P).prod patPoints).declaredPartial (.committed t) = false →
      ((heatPoints P).prod patPoints).Can t s :=
  (compositeOrder P).forwards_commit -- rejected: forwards_commit
