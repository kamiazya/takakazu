import Dimensioned

/-!
Negative control, run by check.sh: this file must fail to elaborate, with exactly one error, at
the second sum. The first sum, of two lengths, shows that the file elaborates up to there.
-/

open Dimensioned

example (a b : Quantity Dim.L) : Quantity Dim.L := a + b

example (a : Quantity Dim.L) (t : Quantity Dim.T) := a + t
