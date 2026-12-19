| kernel / shape | Ir gen | Ir base | Ir gen/base | wall gen (ms) | wall base (ms) | wall gen/base | wall ratio range | T (wall A/A band) |
|---|---|---|---|---|---|---|---|---|
| xorshift32/chain | 168,427,527 | 168,427,527 | 1.000 | 31.60 | 31.45 | 1.005 | 0.76-1.40 | 0.29% |
| xorshift32/buffer | 6,553,616 | 6,553,616 | 1.000 | 0.76 | 0.75 | 1.016 | 0.80-1.24 | 2.19% |
| splitmix64/chain | 1,141,506,062 | 218,759,177 | 5.218 | 229.86 | 68.34 | 3.363 | 2.52-4.43 | 1.65% |
| splitmix64/buffer | 157,286,415 | 34,603,026 | 4.545 | 17.44 | 3.41 | 5.108 | 2.80-9.89 | 7.13% |
| prefix_xor/chain | 654,966,794 | 369,754,121 | 1.771 | 92.53 | 74.87 | 1.236 | 1.05-1.63 | 0.94% |
| prefix_xor/buffer | 83,886,089 | 50,331,656 | 1.667 | 5.59 | 3.49 | 1.600 | 0.80-2.41 | 3.12% |

| kernel / plant | K per block | ΔIr observed | ΔIr expected | ΔIr / Ir(gen) | Ir detects | wall Δ | wall band T | wall detects |
|---|---|---|---|---|---|---|---|---|
| xorshift32/plant1 | 13 | 1,703,936 | 1,703,936 | +1.01% | True | +0.98% | 0.29% | True |
| xorshift32/plant5 | 64 | 8,388,608 | 8,388,608 | +4.98% | True | +7.91% | 0.29% | True |
| xorshift32/plant20 | 257 | 33,685,504 | 33,685,504 | +20.00% | True | +33.37% | 0.29% | True |
| splitmix64/plant1 | 87 | 11,403,264 | 11,403,264 | +1.00% | True | +0.78% | 1.65% | False |
| splitmix64/plant5 | 435 | 57,016,320 | 57,016,320 | +4.99% | True | +6.61% | 1.65% | True |
| splitmix64/plant20 | 1742 | 228,327,424 | 228,327,424 | +20.00% | True | +30.48% | 1.65% | True |
| prefix_xor/plant1 | 50 | 56,885,248 | 6,553,600 | +8.69% | True | +4.29% | 0.94% | True |
| prefix_xor/plant5 | 250 | 83,099,648 | 32,768,000 | +12.69% | True | +13.84% | 0.94% | True |
| prefix_xor/plant20 | 999 | 181,272,576 | 130,940,928 | +27.68% | True | +47.59% | 0.94% | True |

| control | machine code = gen | ΔIr | Ir detects | wall Δ | wall detects |
|---|---|---|---|---|---|
| xorshift32/ctrl_empty | True | 0 | False | -0.29% | False |
| splitmix64/ctrl_empty | True | 0 | False | -1.06% | False |
| splitmix64/ctrl_reorder | False | 0 | False | -0.59% | False |
| prefix_xor/ctrl_empty | False | 50,331,648 | True | +2.42% | True |

| kernel | kernel Ir: default / env -i / 1 MiB env / ASLR off | process Ir: default / env -i / 1 MiB env / ASLR off |
|---|---|---|
| xorshift32 | 168,427,527 / 168,427,527 / 168,427,527 / 168,427,527 | 168,856,902 / 168,722,838 / 168,866,084 / 168,856,902 |
| splitmix64 | 1,141,506,062 / 1,141,506,062 / 1,141,506,062 / 1,141,506,062 | 1,141,934,301 / 1,141,800,237 / 1,141,943,483 / 1,141,934,301 |
| prefix_xor | 654,966,794 / 654,966,794 / 654,966,794 / 654,966,794 | 655,395,027 / 655,260,963 / 655,404,209 / 655,395,027 |

| binary / shape | wall spread (max-min)/median over 15 processes |
|---|---|
| prefix_xor/base/buffer | 76.56% |
| prefix_xor/base/chain | 25.77% |
| prefix_xor/ctrl_empty/chain | 25.68% |
| prefix_xor/gen/buffer | 35.91% |
| prefix_xor/gen/chain | 14.74% |
| prefix_xor/gencopy/buffer | 45.59% |
| prefix_xor/gencopy/chain | 2.62% |
| prefix_xor/plant1/chain | 18.94% |
| prefix_xor/plant20/chain | 26.70% |
| prefix_xor/plant5/chain | 25.82% |
| splitmix64/base/buffer | 57.57% |
| splitmix64/base/chain | 25.86% |
| splitmix64/ctrl_empty/chain | 23.13% |
| splitmix64/ctrl_reorder/chain | 25.25% |
| splitmix64/gen/buffer | 68.25% |
| splitmix64/gen/chain | 24.66% |
| splitmix64/gencopy/buffer | 45.59% |
| splitmix64/gencopy/chain | 10.22% |
| splitmix64/plant1/chain | 24.20% |
| splitmix64/plant20/chain | 24.45% |
| splitmix64/plant5/chain | 21.46% |
| xorshift32/base/buffer | 24.41% |
| xorshift32/base/chain | 24.92% |
| xorshift32/ctrl_empty/chain | 36.17% |
| xorshift32/gen/buffer | 21.16% |
| xorshift32/gen/chain | 31.06% |
| xorshift32/gencopy/buffer | 32.13% |
| xorshift32/gencopy/chain | 24.94% |
| xorshift32/plant1/chain | 22.97% |
| xorshift32/plant20/chain | 25.64% |
| xorshift32/plant5/chain | 21.13% |
