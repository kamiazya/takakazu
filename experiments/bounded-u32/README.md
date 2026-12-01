# bounded-u32

Generate one try of a uniform integer below a bound from a Lean model, as Rust and WESL functions:

```rust
pub fn bounded_u32_try(r: u32, bound: u32) -> [u32; 2]
```

```wgsl
fn bounded_u32_try(r: u32, bound: u32) -> array<u32, 2>
```

`arc4random_uniform(upper_bound)` of OpenBSD (`lib/libc/crypt/arc4random_uniform.c`) returns an integer that is uniform in `[0, upper_bound)` when its candidates are uniform `u32` values. It rejects the candidates below `2^32 mod upper_bound`, so that the accepted ones cover each residue equally often, and reduces the first accepted one with `%`:

```c
if (upper_bound < 2)
        return 0;
/* 2**32 % x == (2**32 - x) % x */
min = -upper_bound % upper_bound;
for (;;) {
        r = arc4random();
        if (r >= min)
                break;
}
return r % upper_bound;
```

`bounded_u32_try` is one iteration of that loop for a candidate `r` that the caller draws from its own generator: it returns `[value, accepted]`. When `accepted` is 1, `value` is the result; when it is 0, the caller draws another candidate. A bound of 0 or 1 gives `[0, 1]`, as the C code returns 0 for both without drawing. The caller's loop, from the unit test of the generated crate, which gives up after 64 rejected tries in a row so that a wrong kernel fails the test instead of looping for ever:

```rust
let mut value = None;
for _ in 0..64 {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    let [v, accepted] = bounded_u32_try(x, 10);
    if accepted == 1 {
        value = Some(v);
        break;
    }
}
assert!(value.expect("64 tries rejected") < 10);
```

## The comparison, `select` and `%` of the IR

The try uses the comparison, the branch-free `select` and the remainder of the straight-line IR of the shared evidentc library (`Evidentc/Ir.lean`):

- `select op a b t f` is `t` if the unsigned comparison `a op b` (`==` or `<`) holds and `f` otherwise. All four operands are evaluated; there is no branch, so a value chosen on a condition, such as a fallback, is a `select`.
- `a % b` needs a divisor that `Ir.Expr.nonZero` shows to be non-zero: a literal other than 0, a `select` of two non-zero values, or the guard `select .eq a (.lit 0) t a`, that is `if a == 0 then t else a`, with `t` non-zero. `Ir.Expr.checked` requires it, and the lowering theorems use it through `Ir.Expr.nonZero_eval`: in Rust, `a % 0` panics and a constant divisor of 0 is a compile error; in WGSL, `a % 0u` is a shader-creation error when the divisor is a const-expression and 0 otherwise (§ 8.8 Arithmetic Expressions of the WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026). The IR gives `a % 0` the value `a` (`BitVec.umod`), so without the rule the lowering theorems would be false.

The lowerings print them as follows (from `generate rust` and `generate wesl`, the comments left out):

```rust
pub fn bounded_u32_try(r: u32, bound: u32) -> [u32; 2] {
    [r % (if bound == 0 { 1 } else { bound }), if r < ((bound ^ 4294967295).wrapping_add(1) % (if bound == 0 { 1 } else { bound })) { 0 } else { 1 }]
}
```

```wgsl
fn bounded_u32_try(r: u32, bound: u32) -> array<u32, 2> {
    return array<u32, 2>(r % select(bound, 1u, bound == 0u), select(1u, 0u, r < (((bound ^ 4294967295u) + 1u) % select(bound, 1u, bound == 0u))));
}
```

In Rust a `select` is an `if` expression. In WGSL it is the built-in function `select(f, t, cond)`, which "Returns t when cond is true, and f otherwise" (§ 17.3.3 select): the value when the condition holds is the second argument, the reverse of a C conditional expression `cond ? t : f`. `(bound ^ 0xffffffff) + 1` is `-bound`, as `xor_add_eq_neg` proves. The guard of the divisor is written at each `%`, because `Ir.Expr.nonZero` is a property of an expression, not of a variable.

## Reference and equivalence

The reference (`BoundedU32/Model.lean`) is the try of the C code above on `BitVec 32`: `tryWords r bound`. `reference_vectors` checks known values by evaluation in the kernel (`decide`): for the bound 3, whose threshold `2^32 mod 3` is 1, the candidate 0 is rejected (`[0, 0]`) and 1 accepted (`[1, 1]`); for the bound `0x80000001`, whose threshold is `0x7fffffff`, `0x7ffffffe` is rejected and `0x7fffffff` and `0xffffffff` are accepted.

| Theorem | Statement |
|---|---|
| `tryProgram_eval` | the IR program returns `tryWords r bound` on every candidate `r` and bound |
| `tryRust_eval`, `tryWgsl_eval` | the Rust and WGSL ASTs of `bounded_u32_try` return `tryWords r bound` on every candidate and bound (from `Evidentc.Ir.ArrayProgram.toRust_eval` and `toWgsl_eval`, which use `Evidentc.Ir.Expr.nonZero_eval`) |
| `tryWgsl_noConstArith` | no `+` or `*` of the WGSL function is a const-expression |
| `accept_iff`, `value_toNat`, `min_toNat` | for a bound `u ≥ 2`, a candidate `r` is accepted exactly when `2^32 mod u ≤ r`, and the value is `r mod u`; `-u % u` on `u32` is `2^32 mod u` |
| `count_accepted` | among the accepted candidates, `2^32 mod u` to `2^32 - 1`, each value `v < u` occurs exactly `⌊2^32 / u⌋` times (through `countP_range'_mod`: `s * q` consecutive natural numbers hold each residue below `s` exactly `q` times) |

So when the caller's candidates are uniform and independent, the value of the first accepted try is uniform below the bound. Not proven: that the caller's candidates are uniform and independent, how many tries are needed (each is accepted with probability above 1/2), that the AST semantics agree with rustc and with WGSL implementations (the assumptions are listed in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`), that the printers print text that parses back to the same AST, and that the reference is the OpenBSD code (it is transcribed by hand; `check_vectors.py` checks it against a Python transcription of the same lines). No proof uses `bv_decide`, so none trusts the compiler through `Lean.ofReduceBool`. `count_accepted` and its lemmas were written here after a search of Lean core (`Init.Data.List.Count`, `Init.Data.List.Range`, `Init.Data.List.Nat.Range`) found no statement on the number of elements with a given residue in a range.

## Why the loop is not in the IR

The rejection loop stays in the caller. Bounded loops are not in the IR, for these reasons:

- The loop that this kernel needs has no bound. A uniform integer below a bound needs as many tries as it takes; the number is finite with probability 1, but no constant bounds it. A constant-bound loop `for i in 0..N` cannot express it: after `N` rejected tries it must return a value that is not uniform, or report failure, so the uniformity that `count_accepted` gives would not hold for its result.
- A constant-bound loop over this IR adds no expressiveness. Without indexing by the counter, `break` or data-dependent bounds, `for i in 0..N { body }` equals the body written `N` times, which the IR already expresses, and `select` gives each iteration its early exit as a value. A loop construct would only make the printed code shorter, at the cost of a block scope, an iteration semantics and their lowering proofs in both targets.
- On a GPU, a loop whose number of iterations depends on the data makes the invocations of a workgroup diverge, and WGSL rejects a call of a function that requires uniform control flow, such as a barrier or a derivative, where the control flow may not be uniform (§ 15.2 Uniformity). A kernel without a loop has no control flow, so it adds no such restriction to its caller, which decides how to loop.

When a model needs a loop, its termination and bound would be stated in the IR's syntax: `for i in 0..N` with `N` a literal and no `break`, whose semantics iterates the body `N` times by structural recursion on `N`, so that it terminates by construction and `N` is the bound; the counter cannot be assigned, and the names declared in the body are dropped after each iteration (block scope). A loop that runs until a condition holds, as here, would need fuel, with `none` when it runs out, and a theorem that bounds the probability of running out, which is outside what the semantics of the IR can state.

## Checks

`bash experiments/bounded-u32/check.sh` builds the proofs, prints their axioms (and fails if one uses `Lean.ofReduceBool`), generates `out/bounded_u32.rs`, `out/bounded_u32.wesl` and `out/vectors.txt` (144 edge cases, among them, for each of 16 bounds, the candidates at the threshold and just below it, where `<` and `<=` differ, and 1000 xorshift32-spread pairs with the bound shifted right by 0 to 31 bits; a row is a candidate, a bound, the value and whether it is accepted), compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh` (each also with the divisor of a `%` made the constant 0, which rustc and naga must reject), checks the known values and the Lean reference vectors against the Python implementation in `check_vectors.py` (which also checks, on a 16-bit version of the try, that every value is accepted equally often), and runs the compiled Rust function on the known values and the reference vectors. The WESL function is validated, not run, here; the crate runs it on lavapipe (`experiments/gpu-conformance`). Finally it runs `generate-crate.sh out/crate`, compiles the resulting `src/lib.rs` with rustc and runs its unit tests, and checks that `scripts/required-bump` refuses the output with exit code 2, because its manifest has no layer fingerprints.

## Crate

`bash experiments/bounded-u32/generate-crate.sh DIR` writes `src/lib.rs` (`generate rust`, then unit tests of the known values and of the caller's loop), `bounded_u32.wgsl` (`generate wesl`) and `manifest.json` (`generate manifest`, the claims) into `DIR`. `experiments/evident-kernels/generate-crate.sh` runs it and moves these files into `crates/evident-kernels/` (`random::bounded_u32`); `experiments/evident-kernels/check.sh` fails when the committed crate differs from that output.
