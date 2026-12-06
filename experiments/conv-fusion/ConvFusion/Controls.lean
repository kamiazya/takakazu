import ConvFusion.Pipeline
import NttConvolution.Controls

/-!
# Rejected fusions, decided by the kernel

The fusion theorems hold for a chain of convolutions with nothing between them. These
controls show, on concrete inputs and by evaluation in the kernel (`decide +kernel`), that a
step between the two filters makes the fusion wrong: the chain `filter h1, step, filter h2`
(`runChain`) differs from the fused form (`fused`, the step dropped) and from the fused form
followed by the step (the step moved after the chain). Every control states the values on
the indices below 8, at the instance of `experiments/ntt-convolution`: `m = 65521`, `n = 8`,
`w = 7669`, `winv = 57490`, `ninv = 57331`. `h = (1, 1, 0, 0, 0, 0, 0, 0)`.

* Crop (`crop_rejected`): the indices from 4 zeroed after the first filter.
* Clip (`clip_rejected`): `min` with `15` after the first filter.
* Nonlinear step (`square_rejected`): the square modulo `m` after the first filter.
* Another modulus (`remod_rejected`): the residues reduced modulo `256` after the first filter.
* Integer rounding (`halve_rejected`): the floor of the half after the first filter.
* Normalization per stage (`norm_twice_rejected`): the fused inverse with `ninv * ninv`
  returns `ninv` times the result, here `57331` in place of `1`.

Each is a single input: a control shows that a fusion across the step is wrong, not how often.

Padding (`padding_rejected`, `padding_enough`) is a separate control: it compares the cyclic
with the linear convolution, not the fused with the staged form, which wraps the same way
(`staged_eq_fused`). The intended result is the linear convolution of three sequences of
four, four and three ones (`lconv` of length 16, twice); the fused cyclic convolution of
length 8 wraps its coefficient of index 8 onto index 0. With four, three and three ones
(`4 + 3 + 3 = 8 + 2`) the two agree on the indices below 8 and the linear one is zero from
index 8.
-/

namespace ConvFusion

open NttConvolution

/-- The ones from index 0 to `l - 1`. -/
def ones (l : Nat) (j : Nat) : Nat := if j < l then 1 else 0

/-- The filter of the controls, `(1, 1, 0, 0, 0, 0, 0, 0)`. -/
def h11 : Nat → Nat := seq [1, 1]

/-- The values on the indices below 8 of the chain `filter h11, s, filter h11`. -/
def chainWith (s : Step) (x : List Nat) : List Nat :=
  (List.range 8).map (runChain M 8 W WINV NINV [.filter h11, s, .filter h11] (seq x))

/-- The values of the fused form, and of the fused form followed by the step. -/
def fusedOf (x : List Nat) : List Nat := (List.range 8).map (fused M 8 W WINV NINV (seq x) h11 h11)
def fusedThen (s : Step) (x : List Nat) : List Nat :=
  (List.range 8).map (s.run M 8 W WINV NINV (fused M 8 W WINV NINV (seq x) h11 h11))

theorem crop_rejected :
    chainWith (.crop 4) [1, 2, 3, 4, 5, 6, 7, 8] = [9, 12, 8, 12, 7, 0, 0, 0] ∧
      fusedOf [1, 2, 3, 4, 5, 6, 7, 8] = [24, 12, 8, 12, 16, 20, 24, 28] ∧
      fusedThen (.crop 4) [1, 2, 3, 4, 5, 6, 7, 8] = [24, 12, 8, 12, 0, 0, 0, 0] := by
  decide +kernel

theorem clip_rejected :
    chainWith (.clip 15) (List.replicate 8 10) = List.replicate 8 30 ∧
      fusedOf (List.replicate 8 10) = List.replicate 8 40 ∧
      fusedThen (.clip 15) (List.replicate 8 10) = List.replicate 8 15 := by
  decide +kernel

theorem square_rejected :
    chainWith .square [1, 2] = [1, 10, 13, 4, 0, 0, 0, 0] ∧
      fusedOf [1, 2] = [1, 4, 5, 2, 0, 0, 0, 0] ∧
      fusedThen .square [1, 2] = [1, 16, 25, 4, 0, 0, 0, 0] := by
  decide +kernel

theorem remod_rejected :
    chainWith (.remod 256) (List.replicate 8 200) = List.replicate 8 288 ∧
      fusedOf (List.replicate 8 200) = List.replicate 8 800 ∧
      fusedThen (.remod 256) (List.replicate 8 200) = List.replicate 8 32 := by
  decide +kernel

theorem halve_rejected :
    chainWith .halve [1] = [0, 0, 0, 0, 0, 0, 0, 0] ∧
      fusedOf [1] = [1, 2, 1, 0, 0, 0, 0, 0] ∧
      fusedThen .halve [1] = [0, 1, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem padding_rejected :
    (List.range 9).map (lconv 16 (lconv 16 (ones 4) (ones 4)) (ones 3)) =
        [1, 3, 6, 9, 10, 9, 6, 3, 1] ∧
      (List.range 8).map (fused M 8 W WINV NINV (ones 4) (ones 4) (ones 3)) =
        [2, 3, 6, 9, 10, 9, 6, 3] := by
  decide +kernel

theorem padding_enough :
    (List.range 9).map (lconv 16 (lconv 16 (ones 4) (ones 3)) (ones 3)) =
        [1, 3, 6, 8, 8, 6, 3, 1, 0] ∧
      (List.range 8).map (fused M 8 W WINV NINV (ones 4) (ones 3) (ones 3)) =
        [1, 3, 6, 8, 8, 6, 3, 1] := by
  decide +kernel

theorem norm_twice_rejected :
    (List.range 8).map (intt M 8 WINV (NINV * NINV)
        (fun i => ntt M 8 W (seq [1]) i * spec12 M 8 W (seq [1]) (seq [1]) i % M)) =
        [57331, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.range 8).map (fused M 8 W WINV NINV (seq [1]) (seq [1]) (seq [1])) =
        [1, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end ConvFusion
