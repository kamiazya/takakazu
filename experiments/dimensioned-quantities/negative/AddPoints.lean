import Dimensioned

/-!
Negative control, run by check.sh: this file must fail to elaborate, with exactly one error, at
the sum of two points. The difference of the same points, a quantity, shows that the file
elaborates up to there.
-/

open Dimensioned

example (p q : Point Dim.Θ) : Quantity Dim.Θ := q -ᵥ p

example (p q : Point Dim.Θ) := p + q
