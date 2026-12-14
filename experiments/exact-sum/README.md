# exact-sum

The sum of `f32` values as one function of the inputs, whatever the order in which threads, workgroups or a grid add them: an exact accumulator of bounded size, whose addition is associative and commutative, rounded once to nearest even, with a fixed policy for NaN, infinities and the sign of zero.

Ordinary floating point summation rounds after every addition, so its result depends on the order and grouping of the additions, even when every addition is correctly rounded. A parallel reduction chooses that grouping from the number of threads and workgroups, so the same inputs can give different bits on different hardware or launch sizes. This experiment defines a sum that cannot depend on them, proves it in Lean, and prototypes it in Rust and WGSL.

The Lean package `ExactSum` depends on Lean core and the shared evidentc library only (no mathlib). The Rust and WGSL prototypes are written by hand, not generated from the model, and are tested against it.

## Design

Every finite binary32 value is an integer multiple of `2^-149`, the smallest subnormal (`Evidentc.Binary32.units`), and its magnitude is below `2^277` such units (`ExactSum.units_lt`). The exact sum of `n` finite values is therefore an integer below `n · 2^277` in magnitude. The accumulator holds:

- the exact sum, as ten 32-bit words, least significant first, in two's complement modulo `2^320`. For at most `2^42` inputs the sum lies in `[-2^319, 2^319)`, so the words hold it exactly. `2^42` is a bound that suffices, not the largest one: since the largest finite value is `(2^24 - 1) · 2^253` units, no list of up to about `2^42 + 2^18` inputs can leave that range, and the theorems use the rounder `2^42`;
- five flags: a NaN was seen, `+∞` was seen, `-∞` was seen, some input was seen, some input was not `-0`.

One input is added by placing its 24-bit significand at its exponent (a shift across at most two words) and adding or subtracting it with a carry or borrow chain. Two accumulators are merged by adding the words with a carry chain and or-ing the flags. Merging is associative and commutative, with the empty accumulator as identity, so a thread can accumulate any subset of the inputs in any order, and workgroups and the grid can merge the partial accumulators along any tree. The sum is rounded to `f32` once, at the end, from the bits: the significand is the 24 bits below the leading one, the round bit the next one, and the sticky bit says whether any lower bit is set.

### Policy for NaN, infinities and zero

| Inputs | Result |
|---|---|
| a NaN, or both `+∞` and `-∞` | the quiet NaN `0x7FC00000` |
| otherwise `+∞` (or `-∞`) among them | `+∞` (or `-∞`) |
| otherwise, an exact sum `S ≠ 0` (in units of `2^-149`) | `S` rounded to nearest, ties to even; `±∞` when it rounds to `2^128` or more |
| otherwise (`S = 0`), at least one input and every input `-0` | `-0` |
| otherwise (`S = 0`), including the empty list | `+0` |

The zero sign is chosen to be the one that a sequential sum in round-to-nearest-even gives in every order: `-0 + -0` is `-0`, every other exact zero sum is `+0`, and binary32 addition never rounds a nonzero sum to zero, so a sequential sum of finite values is `-0` exactly when every input is `-0`. That argument is not a theorem here: only the case of two inputs is proven, where the policy is IEEE 754 addition as the shared library models it (`ExactSum.reproSum_pair`). The empty sum is `+0`, a choice: IEEE 754 does not define a sum of no values, and `-0` (the identity of IEEE addition) would also be consistent. A NaN result is always `0x7FC00000`; the sign and payload of NaN inputs are not propagated.

The GPU prototype reads and writes `f32` values as their `u32` bit patterns and uses only integer arithmetic, so WGSL's latitude for floating point (rounding either way, flushing subnormals) does not affect it. Code that reads the result as an `f32` on a GPU may still flush a subnormal result to zero.

## Theorems

| Theorem | Statement |
|---|---|
| `ExactSum.Acc.add_assoc`, `Acc.add_comm`, `Acc.zero_add` | the accumulator (an `Int` and five flags) is a commutative monoid |
| `ExactSum.Acc.ofList_append`, `Acc.ofList_flatten` | the accumulator of a list cut into chunks is the sum of the accumulators of the chunks |
| `ExactSum.Acc.ofList_perm`, `ExactSum.reproSum_perm` | the accumulator and the policy do not depend on the order of the inputs |
| `ExactSum.Tree.reduce_perm` | every reduction tree whose leaves hold, in any order and split in any way, a permutation of the inputs gives the accumulator of the list, and rounded once the policy |
| `ExactSum.Acc.round_ofList` | the accumulator rounded once is the policy `ExactSum.reproSum`, whose finite nonzero case is `Evidentc.Binary32.ofRat` of the exact sum |
| `ExactSum.reproSum_pair` | on two inputs the policy is `Evidentc.Binary32.add`, on every pair of bit patterns |
| `ExactSum.isNegZero_iff` | the `-0` test holds exactly for `0x80000000` |
| `ExactSum.roundBits_eq` | rounding an integer with the round bit and the sticky bit is `Evidentc.Binary32.roundMag p 1` |
| `ExactSum.val_addWords`, `ExactSum.addWords_toWords` | adding lists of 32-bit words with a carry chain, the last carry dropped, adds their values modulo `2^(32 n)` |
| `ExactSum.Bounded.ofAcc_add`, `Bounded.ofList_eq`, `Bounded.ofList_perm` | the ten-word accumulator of a list is the image of the exact one, for any number of inputs, and so does not depend on the order |
| `ExactSum.units_lt`, `ExactSum.capacity` | a finite value has fewer than `2^277` units; for at most `2^42` inputs (a sufficient bound, not the largest) the ten words, read in two's complement, are the exact sum |
| `ExactSum.Bounded.round_ofList`, `ExactSum.Tree.reduceBounded_perm` | for at most `2^42` inputs the ten-word accumulator, reduced along any tree and rounded from its bits, is the policy |
| `ExactSum.overflow_beyond_capacity` | a bound is needed: `2^43` copies of the largest finite value wrap the words and round to `-∞`, where the policy is `+∞`. Between `2^42` and `2^43` nothing is proven either way |
| `ExactSum.ties_order_dependent`, `cancellation_order_dependent`, `overflow_order_dependent` | the sequential binary32 sum gives different bits for `2^24 + 1 + 1`, `2^100 + 1 - 2^100` and `max + max - max` than for a permutation of each, where the policy gives one result |

`check.sh` prints the axioms of these theorems: `propext`, `Classical.choice` and `Quot.sound` only. The concrete statements are decided by the kernel (`decide +kernel`), not by `native_decide`.

## Claims

The manifest (`lake exe generate manifest`) lists the claims with their status. In short:

- **Proven:** the policy, the monoid of accumulators, permutation and partition invariance (unbounded and in ten words), the carry chain, the capacity `2^42` and the need for a bound, the final rounding from round and sticky bits, the agreement with `Evidentc.Binary32.add` on pairs, and the order dependence of ordinary summation on three lists.
- **Assumed:** the host's `f32` addition and `f64`-to-`f32` conversion, which the tests use as oracles, are IEEE 754 operations with roundTiesToEven. The rounding is proven against the shared library's model of roundTiesToEven, `Evidentc.Binary32.ofRat`; the shared library tests that model against the host's floating point and does not prove it against the real numbers.
- **Tested:** the compiled Lean reference against the policy and against an independent Python implementation on the vectors; the Rust prototype against the vectors in six orders and partitions, against the host's `f32` sums of pairs under bit equality up to NaN (`scripts/f32_results.rs`: the same bits on results that are not NaN, and a NaN for a NaN; each of the 33120 NaN results has other bits than the host's, so plain bit equality does not hold there) and the `f64` sums of short lists whose sum is exact in `f64` (no NaN result, the same bits), and against ordinary summation; `check.sh` also shows that the comparison of pairs passes a NaN of other bits and fails a NaN changed to `+0` and a value changed to a NaN; the WGSL prototype validated by naga and run on Mesa lavapipe against the vectors and the Rust prototype (`experiments/gpu-conformance/run-exact-sum.sh`, run by hand, recorded in `records/exact-sum.json`). Each tested claim states its counts, and `check.sh` verifies them (`tested-claims.txt`).
- **Unknown:** any theorem about the Rust or WGSL code, the GPU values on other drivers or hardware, and other formats and reductions.

## Prototypes

`prototype/exact_sum.rs` is a Rust module: `Acc` with `push(f32)`, `merge(&Acc)` and `round() -> f32`, and `exact_sum(&[f32]) -> f32`. `prototype/exact_sum.wesl` is plain WGSL with the same functions and two compute entries: `partial_sums`, where each workgroup of 64 invocations accumulates one chunk of the inputs, each invocation a strided subset, and merges the 64 accumulators as a tree in workgroup memory; and `finish`, where one invocation merges the workgroups' accumulators and rounds. The state of one accumulator is eleven `u32` words, so a workgroup of 64 needs 2816 bytes of workgroup memory.

Adding one input costs a shift and up to two carry or borrow chains over at most ten words; merging two accumulators costs ten additions with carry; the rounding runs once. No speed is measured here.

## Searched before writing

Lean core v4.19.0 already has two's complement on a fixed width (`BitVec.ofInt`, `BitVec.toInt`, `BitVec.toInt_ofInt`). The model proves that its encoding is `BitVec.ofInt 320` and that ten words read in two's complement are `BitVec.toInt` of their value (`ExactSum.encode_eq_ofInt`, `ExactSum.decode_eq_toInt`), but keeps the accumulator as a list of 32-bit words with its own carry chain, because that is the state and the addition of the prototypes; Lean core has the carry of one bit (`BitVec.carry`, `BitVec.adc`), not of a word, and no multi-word natural number. The rounding reuses `Evidentc.Binary32.roundMag` and `ofRat`. mathlib is not used.

## Related work

- **Kulisch accumulators** (U. Kulisch and W. L. Miranker, *Computer Arithmetic in Theory and Practice*, 1981; U. Kulisch, *Computer Arithmetic and Validity*, 2nd ed., 2013). A fixed-point register wide enough for every product of two floating point numbers and for many of their sums makes the dot product exact; the result is rounded once. For binary64 products the register has about 4288 bits. This experiment is the same idea for sums of binary32 values, which need only 277 bits plus guard bits for the number of inputs: 320 bits, ten 32-bit words.
- **ExBLAS** (S. Collange, D. Defour, S. Graillat and R. Iakymchuk, "Numerical reproducibility for the parallel reduction on multi- and many-core architectures", *Parallel Computing* 49, 2015; R. Iakymchuk et al., ExBLAS). A correctly rounded, reproducible sum and dot product for binary64 on CPUs and GPUs: each thread keeps a short floating point expansion (error-free transformations), which it flushes into a Kulisch-style superaccumulator of 64-bit words, one per group of threads; superaccumulators are merged and rounded once. The expansions make the common case fast; this experiment has no such fast path and accumulates every input into words.
- **ReproBLAS** (J. Demmel and H. D. Nguyen, "Fast reproducible floating-point summation", ARITH 21, 2013; P. Ahrens, J. Demmel and H. D. Nguyen, "Algorithms for efficient reproducible floating point summation", *ACM Transactions on Mathematical Software* 46(3), 2020). Binned (indexed) floating point: each input is split into parts aligned to fixed bin boundaries that do not depend on the data order, and a few bins (for example three) are summed exactly in floating point. The result is reproducible in every order with a small state, but it is not the correctly rounded sum; its error bound depends on the number of bins. This experiment chooses exactness and correct rounding instead, at the cost of a larger state (eleven words) and integer carry chains.

## Scope and limits

- Only sums of binary32 values with round-to-nearest-even of the result. Not covered: binary16 and binary64, other rounding directions, dot products, flushing subnormals to zero, a NaN payload policy.
- The prototypes are not lowered from the model, so no theorem is about them. The shifts that place a significand in the words, the borrow chain of a negative input, the two's complement negation, the leading-bit search and the extraction of the round and sticky bits are tested only. Lowering them through the shared IR would need loops over arrays of words with carries; this experiment does not change the shared IR, its types or its lowerings.
- The capacity `2^42` inputs in total is proven sufficient for the model (it is not the largest count that cannot wrap) and not enforced by the prototypes: the Rust prototype documents it (`CAPACITY`), and the WGSL prototype takes a `u32` count, below `2^32`. Partial accumulators may hold any number of inputs, since the words are a sum modulo `2^320`; only the total matters.
- The GPU run is on one CPU Vulkan driver (lavapipe), by hand; GPU hardware and other drivers are not tested. The model proves that every reduction tree gives the same accumulator; it does not model the scheduling, memory or barriers of a GPU.
- Rounding is proven against `Evidentc.Binary32.ofRat`, the shared library's model of round-to-nearest-even on bit patterns, not against the real numbers.

## Running

```sh
export RUSTUP_TOOLCHAIN=1.97.1
bash experiments/exact-sum/check.sh
bash experiments/gpu-conformance/run-exact-sum.sh   # by hand; needs lavapipe (see that README)
```

`check.sh` builds the proofs with every Lean process under a bound of 3 GiB of resident memory (`scripts/lean-mem.py`), checks the axioms, generates the vectors and the manifest into `out/`, checks the vectors with `check_vectors.py`, compiles the Rust prototype with rustc and validates the WGSL prototype with naga, runs `vectors_cpu.rs`, and verifies the tested claims. Its negative controls: a ties-away rounding and an any-`-0` zero policy refuted in the kernel on known inputs; a vectors file with one changed result rejected by `check_vectors.py`; three mutated Rust prototypes (no carry in the merge, ties away from zero, `-0` for the empty sum) rejected by `vectors_cpu.rs`; and a manifest with a wrong count rejected by the tested-claims verification.

The vectors (`lake exe generate vectors`) are lines `n x1 .. xn = w0 .. w9 flags result`: the number of inputs in decimal, then hexadecimal words: the inputs, the ten words of the accumulator, the flags (bit 0 NaN, bit 1 `+∞`, bit 2 `-∞`, bit 3 an input, bit 4 an input other than `-0`) and the result. They hold 39 edge cases (zeros, NaN, infinities, overflow at the threshold `max + 2^103`, ties, subnormals, cancellation, and lists of 1000 and 8195 inputs), 400 lists of random bit patterns, 400 lists of random finite values, and 404 lists of values that cancel up to a few small ones.
