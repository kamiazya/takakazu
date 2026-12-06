import LsiWitness.Analyze
import NttConvolution.Kernel

/-!
# The transform route for a recognized operator

When the checker returns `lsi h`, the operator can be replaced by the convolution through the
number-theoretic transform of `experiments/ntt-convolution`: the inverse transform of the
pointwise product of the transforms of `h` and of the input. `transform_route`: for admissible
parameters this is the operator's output on every input and every index below `n`; it is
`recognition_sound` and `NttConvolution.intt_mul_ntt`. `transform_route_instance`: the same for
the length 8 and the instance of that experiment (`m = 65521`, `w = 7669`, `winv = 57490`,
`ninv = 57331`, `NttConvolution.instance_accepts`).

This module imports Lean core, evidentc and `NttConvolution` only; through `NttConvolution` it
depends transitively on `experiments/modular-arithmetic`.
-/

namespace LsiWitness

open NttConvolution

theorem transform_route {m n w ninv winv : Nat} (hadm : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) {op : Op} {h : List Nat} (ha : analyze n m op = .lsi h)
    (x : Nat → Nat) {k : Nat} (hk : k < n) :
    intt m n winv ninv (fun i => ntt m n w (ofList h) i * ntt m n w x i % m) k = eval n m op x k := by
  rw [intt_mul_ntt hadm hwinv _ _ hk, recognition_sound ha x hk]

theorem transform_route_instance {op : Op} {h : List Nat} (ha : analyze 8 M op = .lsi h)
    (x : Nat → Nat) {k : Nat} (hk : k < 8) :
    intt M 8 WINV NINV (fun i => ntt M 8 W (ofList h) i * ntt M 8 W x i % M) k = eval 8 M op x k :=
  transform_route instance_accepts.1 instance_accepts.2.1 ha x hk

end LsiWitness
