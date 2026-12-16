import Evidentc.Transform.Pass

/-!
# A checked pass after a source-level transformation

`Checked.sound_after` composes a transformation `r` of source programs with a checked pass `g`
(`Evidentc.Transform.Pass`). The transformation is given only by its effect: on every program
and every input, the transformed program `r p` has the value of a **reference program**
`spec p` (`hr`). Then whatever `g` accepts from `r p` is related, by `g`'s own relations, to
the reference program:

* for every target input `y` and source input `x` with `g.inRel y x`,
  `g.outRel (S.eval (spec p) x) (T.eval q y)`.

`Checked.eval_after` is the same as an equality, when `g`'s `outRel` implies equality.

`spec = id` is an exact transformation: the result is related to the original program `p`.
With `spec ≠ id` (a transformation that changes the result, as a rewrite that rounds
differently), the statement is **correctness relative to the selected reference program
`spec p`**, not equivalence to the original program, nor to the model it was generated from, nor
satisfaction of that model's requirements. The bridge from the original specification to the
reference program (numeric error, domain, required properties) is a separate obligation, not
stated here.

The only hypothesis about `r` is `hr`, quantified over every program and every input. A side
condition of the transformation (an assumption on the binary32 interface, say) therefore has
to be discharged before `hr` can be given; the statement has no other place for it, so it
cannot be dropped. Neither lemma changes `g`'s relations, so a pass whose target takes more
input than its source (an out-of-range behaviour, projected away by `inRel`) keeps it.

This is not `Checked.comp (Checked.ofTotal r _) g`: `ofTotal` requires the transformation to
keep the value of every program, which a rewrite with `spec ≠ id` does not.

This module depends on Lean core only.
-/

namespace Evidentc.Transform

variable {I₁ O₁ I₂ O₂ : Type} {S : Lang I₁ O₁} {T : Lang I₂ O₂}

namespace Checked

/-- A transformation `r` of source programs that computes the reference program `spec`
(`hr`), then the checked pass `g`: what `g` accepts from `r p` is related, by `g`'s relations,
to the reference program `spec p`. With `spec ≠ id` this is correctness relative to `spec p`,
not equivalence to `p`. -/
theorem sound_after (g : Checked S T) (r spec : S.Prog → S.Prog)
    (hr : ∀ p x, S.eval (r p) x = S.eval (spec p) x) {p : S.Prog} {q : T.Prog}
    (hq : g.run (r p) = .ok q) {y : I₂} {x : I₁} (hyx : g.inRel y x) :
    g.outRel (S.eval (spec p) x) (T.eval q y) :=
  hr p x ▸ g.sound (r p) q hq y x hyx

/-- `sound_after` as an equality, when the source and the target have the same observations
and `g`'s `outRel` implies equality: the accepted program returns what the reference program
`spec p` returns, on related inputs. With `spec ≠ id` this is correctness relative to `spec p`,
not equivalence to `p`. -/
theorem eval_after {O : Type} {S : Lang I₁ O} {T : Lang I₂ O} (g : Checked S T)
    (r spec : S.Prog → S.Prog)
    (hr : ∀ p x, S.eval (r p) x = S.eval (spec p) x) (hg : ∀ a b, g.outRel a b → a = b)
    {p : S.Prog} {q : T.Prog} (hq : g.run (r p) = .ok q) {y : I₂} {x : I₁}
    (hyx : g.inRel y x) : T.eval q y = S.eval (spec p) x :=
  (hg _ _ (g.sound_after r spec hr hq hyx)).symm

end Checked

end Evidentc.Transform
