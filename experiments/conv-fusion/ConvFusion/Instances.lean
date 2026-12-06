import ConvFusion.Fusion

/-!
# The instances of the vectors

The six parameter sets of the pre-registration, each checked admissible by the kernel
(`instances_ok`, `decide +kernel`), with `winv = w^(n-1)` modulo `m`. On each, the staged and
the fused forms agree on every input (`instances_fuse`, from `staged_eq_fused`).

| `m` | `n` | `w` | `winv` | `ninv` |
|---|---|---|---|---|
| 17 | 1 | 1 | 1 | 1 |
| 17 | 4 | 4 | 13 | 13 |
| 17 | 8 | 2 | 9 | 15 |
| 257 | 16 | 249 = 3^16 % 257 | 32 | 241 |
| 65521 | 8 | 7669 | 57490 | 57331 |
| 65 = 5 * 13 | 4 | 57 | 8 | 49 |

The last modulus is composite: the parameters are admissible although the residues modulo
`65` are not a field (`57` has order 4 modulo `5` and modulo `13`).

This module depends on Lean core and `NttConvolution` only.
-/

namespace ConvFusion

open NttConvolution

/-- Parameters of the transform. -/
structure Params where
  m : Nat
  n : Nat
  w : Nat
  winv : Nat
  ninv : Nat
  deriving DecidableEq, Repr

/-- The hypotheses of the fusion theorems. -/
def Params.ok (p : Params) : Prop :=
  Admissible p.m p.n p.w p.ninv ∧ p.winv % p.m = p.w ^ (p.n - 1) % p.m

instance (p : Params) : Decidable p.ok := inferInstanceAs (Decidable (_ ∧ _))

/-- The instances of the vectors, in the order of the pre-registration. -/
def instances : List Params :=
  [⟨17, 1, 1, 1, 1⟩, ⟨17, 4, 4, 13, 13⟩, ⟨17, 8, 2, 9, 15⟩, ⟨257, 16, 249, 32, 241⟩,
    ⟨65521, 8, 7669, 57490, 57331⟩, ⟨65, 4, 57, 8, 49⟩]

theorem instances_ok : ∀ p ∈ instances, p.ok := by decide +kernel

/-- On every instance, the staged and the fused forms agree on every input. -/
theorem instances_fuse : ∀ p ∈ instances, ∀ (x h1 h2 : Nat → Nat) (k : Nat),
    staged p.m p.n p.w p.winv p.ninv x h1 h2 k = fused p.m p.n p.w p.winv p.ninv x h1 h2 k :=
  fun p hp x h1 h2 k => staged_eq_fused (instances_ok p hp).1 (instances_ok p hp).2 x h1 h2 k

end ConvFusion
