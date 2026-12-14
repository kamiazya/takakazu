/-!
# Equality of strings without `Classical.choice`

From Lean v4.36, `==` on `String` is the `BEq` of `String.instLinearOrderPackage`, whose proofs
depend on `Classical.choice`, so every definition that compares strings with `==` or `!=`
depends on it too. Evidentc's definitions and the theorems about them claim only `propext` and
`Quot.sound` where they did on Lean v4.19. This instance, taken before core's, decides string
equality by `String`'s `DecidableEq`, which depends on no axiom; every root module of the
library imports it, except `Evidentc.Outcomes`, which imports nothing (its check in
experiments/failure-outcomes keeps it so) and claims the standard axioms.
-/

namespace Evidentc

instance (priority := high) instBEqString : BEq String := ⟨fun a b => decide (a = b)⟩

instance instLawfulBEqString : @LawfulBEq String instBEqString where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

end Evidentc
