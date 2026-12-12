import SeparableConv.Certificate
import SeparableConv.Conv2
import SeparableConv.Finder
import SeparableConv.Cost
import SeparableConv.Controls
import SeparableConv.Kernel

/-!
# separable-conv

The two-dimensional convolution over `Int` of an `n1 × n2` image by a `k1 × k2` kernel, cyclic
and full linear, and its separable form (two one-dimensional passes) for a kernel that is an
outer product `u ⊗ v`:

* `SeparableConv.Certificate`: the trusted checker `check` of a certificate `(u, v)` (H1);
* `SeparableConv.Conv2`: the convolutions and the separable forms, proven equal (H2);
* `SeparableConv.Finder`: the untrusted finder and `separate?` (H3);
* `SeparableConv.Cost`: the operation counts and the cost model of conv-cost-model (H4);
* `SeparableConv.Controls`: the negative controls C1 to C6 and C8;
* `SeparableConv.Kernel`: the generated `u32` programs on a `4 × 4` cyclic image (H5, C7).

The hypotheses H1 to H5 are those of `PREREGISTRATION.md`.
-/
