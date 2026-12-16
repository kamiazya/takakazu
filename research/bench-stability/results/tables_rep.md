| kernel / shape | Ir gen | Ir base | Ir gen/base | wall gen (ms) | wall base (ms) | wall gen/base | wall ratio range | T (wall A/A band) |
|---|---|---|---|---|---|---|---|---|
| xorshift32/chain | 168,427,527 | 168,427,527 | 1.000 | 31.53 | 31.59 | 0.998 | 0.74-1.32 | 0.25% |
| xorshift32/buffer | 6,553,616 | 6,553,616 | 1.000 | 0.76 | 0.77 | 0.978 | 0.80-1.16 | 5.52% |
| splitmix64/chain | 1,141,506,062 | 218,759,177 | 5.218 | 227.54 | 68.16 | 3.338 | 3.00-4.38 | 1.26% |
| splitmix64/buffer | 157,286,415 | 34,603,026 | 4.545 | 15.95 | 3.24 | 4.929 | 3.00-7.88 | 2.70% |
| prefix_xor/chain | 654,966,794 | 369,754,121 | 1.771 | 91.78 | 74.76 | 1.228 | 1.05-1.60 | 1.01% |
| prefix_xor/buffer | 83,886,089 | 50,331,656 | 1.667 | 5.49 | 3.57 | 1.536 | 1.06-2.13 | 2.47% |

| kernel / plant | K per block | ΔIr observed | ΔIr expected | ΔIr / Ir(gen) | Ir detects | wall Δ | wall band T | wall detects |
|---|---|---|---|---|---|---|---|---|
| xorshift32/plant1 | 13 | 1,703,936 | 1,703,936 | +1.01% | True | +2.20% | 0.25% | True |
| xorshift32/plant5 | 64 | 8,388,608 | 8,388,608 | +4.98% | True | +9.41% | 0.25% | True |
| xorshift32/plant20 | 257 | 33,685,504 | 33,685,504 | +20.00% | True | +35.02% | 0.25% | True |
| splitmix64/plant1 | 87 | 11,403,264 | 11,403,264 | +1.00% | True | +1.87% | 1.26% | True |
| splitmix64/plant5 | 435 | 57,016,320 | 57,016,320 | +4.99% | True | +7.77% | 1.26% | True |
| splitmix64/plant20 | 1742 | 228,327,424 | 228,327,424 | +20.00% | True | +31.57% | 1.26% | True |
| prefix_xor/plant1 | 50 | 56,885,248 | 6,553,600 | +8.69% | True | +4.35% | 1.01% | True |
| prefix_xor/plant5 | 250 | 83,099,648 | 32,768,000 | +12.69% | True | +12.82% | 1.01% | True |
| prefix_xor/plant20 | 999 | 181,272,576 | 130,940,928 | +27.68% | True | +46.64% | 1.01% | True |

| control | machine code = gen | ΔIr | Ir detects | wall Δ | wall detects |
|---|---|---|---|---|---|
| xorshift32/ctrl_empty | True | 0 | False | -0.43% | False |
| splitmix64/ctrl_empty | True | 0 | False | -0.52% | False |
| splitmix64/ctrl_reorder | False | 0 | False | +0.51% | False |
| prefix_xor/ctrl_empty | False | 50,331,648 | True | +2.83% | True |

| kernel | kernel Ir: default / env -i / 1 MiB env / ASLR off | process Ir: default / env -i / 1 MiB env / ASLR off |
|---|---|---|
| xorshift32 | 168,427,527 / 168,427,527 / 168,427,527 / 168,427,527 | 168,856,902 / 168,722,838 / 168,866,084 / 168,856,902 |
| splitmix64 | 1,141,506,062 / 1,141,506,062 / 1,141,506,062 / 1,141,506,062 | 1,141,934,301 / 1,141,800,237 / 1,141,943,483 / 1,141,934,301 |
| prefix_xor | 654,966,794 / 654,966,794 / 654,966,794 / 654,966,794 | 655,395,027 / 655,260,963 / 655,404,209 / 655,395,027 |

| binary / shape | wall spread (max-min)/median over 15 processes |
|---|---|
| prefix_xor/base/buffer | 41.21% |
| prefix_xor/base/chain | 25.01% |
| prefix_xor/ctrl_empty/chain | 24.46% |
| prefix_xor/gen/buffer | 23.78% |
| prefix_xor/gen/chain | 14.04% |
| prefix_xor/gencopy/buffer | 10.69% |
| prefix_xor/gencopy/chain | 3.25% |
| prefix_xor/plant1/chain | 26.60% |
| prefix_xor/plant20/chain | 24.83% |
| prefix_xor/plant5/chain | 24.63% |
| splitmix64/base/buffer | 51.77% |
| splitmix64/base/chain | 24.96% |
| splitmix64/ctrl_empty/chain | 26.38% |
| splitmix64/ctrl_reorder/chain | 24.00% |
| splitmix64/gen/buffer | 42.55% |
| splitmix64/gen/chain | 9.61% |
| splitmix64/gencopy/buffer | 19.71% |
| splitmix64/gencopy/chain | 24.03% |
| splitmix64/plant1/chain | 16.58% |
| splitmix64/plant20/chain | 24.30% |
| splitmix64/plant5/chain | 26.68% |
| xorshift32/base/buffer | 19.86% |
| xorshift32/base/chain | 26.90% |
| xorshift32/ctrl_empty/chain | 25.91% |
| xorshift32/gen/buffer | 18.53% |
| xorshift32/gen/chain | 25.57% |
| xorshift32/gencopy/buffer | 20.50% |
| xorshift32/gencopy/chain | 25.22% |
| xorshift32/plant1/chain | 23.19% |
| xorshift32/plant20/chain | 27.37% |
| xorshift32/plant5/chain | 24.50% |
