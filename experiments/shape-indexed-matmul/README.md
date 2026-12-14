# shape-indexed-matmul

Matrices whose shape is part of their type, over the integers modulo `2^32`, with their product. The experiment proves the laws of the product in a Lean model, emits one function per shape through the indexed programs of the evidentc library, and asks how much of the shape a target type can carry: a hand-written const-generic Rust type is tested against the model, and the forms that Rust and WGSL might be expected to offer for a shape (flat storage of computed length, a shape computed by arithmetic, a function generic over the shape) are compiled with the pinned tools and their outcomes recorded. The proofs use Lean core and evidentc only (no mathlib).

It tests two hypotheses of `docs/type-realization-plan.md`, H9 and H10; the outcome for each is under "Hypotheses" below. The other hypotheses of that plan belong to separate experiments.

Entries are words modulo `2^32` so that the product is exact: no rounding enters, and a difference between the model and a target is a difference in the shape or the layout, not in the arithmetic.

## Design

**The model** (`ShapeIndexedMatmul/Model.lean`). `Matrix m n` is the type of functions from `Fin m` and `Fin n` to `BitVec 32`: mathlib's `Matrix (Fin m) (Fin n) (BitVec 32)` unfolded, written here without mathlib. The product is `(A * B) i k = ∑ j, A i j * B j k`, with `sum`, a recursion on the number of terms, for `∑`. The multiplication is an instance of `HMul (Matrix l m) (Matrix m n) (Matrix l n)`: the inner dimension is one variable, so a product of mismatched shapes has no instance and does not elaborate. `one n` is the identity matrix.

**The flat representation.** `A.flat` is the list of the `m * n` words of `A` in row-major order: entry `(i, j)` is word `i * n + j`. `Matrix.ofFlat m n w` reads a matrix back from a list of words.

**The program** (`ShapeIndexedMatmul/Kernel.lean`). `kernel r k c` is an indexed program (`Evidentc.Ir.IndexedProgram`) on one array of `r * k + k * c + r * c` words: the left matrix, the right matrix and the product, each row-major. It reads every input word once into a declaration and stores each word of the product, a sum of `k` products. It is straight-line code; the shape is three numbers fixed when the program is built, as the IR requires. The emitted WESL for `2×3 · 3×2`:

```wgsl
fn matmul_2x3_3x2(state: ptr<function, array<u32, 16>>) {
    let w0 = (*state)[0u];
    let w1 = (*state)[1u];
    let w2 = (*state)[2u];
    let w3 = (*state)[3u];
    let w4 = (*state)[4u];
    let w5 = (*state)[5u];
    let w6 = (*state)[6u];
    let w7 = (*state)[7u];
    let w8 = (*state)[8u];
    let w9 = (*state)[9u];
    let w10 = (*state)[10u];
    let w11 = (*state)[11u];
    (*state)[12u] = (w0 * w6) + ((w1 * w8) + (w2 * w10));
    (*state)[13u] = (w0 * w7) + ((w1 * w9) + (w2 * w11));
    (*state)[14u] = (w3 * w6) + ((w4 * w8) + (w5 * w10));
    (*state)[15u] = (w3 * w7) + ((w4 * w9) + (w5 * w11));
}
```

Its type says "16 words". That 16 is `2·3 + 3·2 + 2·2`, which words are which matrix, and that the inner dimensions agree, are not in the type: they are in the generator. `kernelOf? a b` returns a program only when the number of columns of `a` is the number of rows of `b`, and `generate wesl-shape 2 3 2 2` prints nothing.

**The const-generic Rust type** (`matrix.rs`). `Matrix<const R: usize, const C: usize>` wraps `[[u32; C]; R]`, and the product is

```rust
impl<const R: usize, const K: usize> Matrix<R, K> {
    pub fn mul<const C: usize>(&self, rhs: &Matrix<K, C>) -> Matrix<R, C> { /* three loops */ }
}
```

Here the agreement of the inner dimensions is in the signature: the same parameter `K` appears on both sides. This file is written by hand. The Rust AST of the shared library has no const parameters, so the text cannot be printed from an AST with a lowering theorem; it is tested against the model and nothing is proven about it.

## Theorems

`Axioms.lean` lists them with their axioms; every one depends on `propext`, `Classical.choice` and `Quot.sound` at most.

| Statement | Theorem |
|---|---|
| `(A * B) * C = A * (B * C)` for every `l×m`, `m×n` and `n×o` matrix | `Matrix.mul_assoc` |
| `one m * A = A` and `A * one n = A` | `Matrix.one_mul`, `Matrix.mul_one` |
| the entries of a product and of the identity | `Matrix.mul_apply`, `Matrix.one_apply` |
| `A.flat` has `m * n` words, and word `i * n + j` is `A i j` | `Matrix.flat_length`, `Matrix.getElem?_flat` |
| `ofFlat m n A.flat = A`, and `(ofFlat m n w).flat = w` for every list `w` of `m * n` words | `Matrix.ofFlat_flat`, `Matrix.flat_ofFlat` |
| `kernel r k c` on `A.flat ++ B.flat ++ out` leaves `A.flat ++ B.flat ++ (A * B).flat`, under every behavior of an out-of-range access, when `r * k + k * c ≤ 64` and the array has fewer than `2^32` words | `kernel_runWith_flat` (from `kernel_runWith`, `flatProduct_flat`) |
| `kernelOf? a b` returns a program exactly when `a.cols = b.rows`, and it is `kernel a.rows a.cols b.cols` | `kernelOf?_ok_iff`, `kernelOf?_eq` |
| the Rust and the WGSL AST lowered from `kernel r k c` leave the same words, whenever the checked lowering succeeds, `r * k + k * c ≤ 64` and the array has fewer than `2^32` words | `kernelRust_run`, `kernelWgsl_run`, with `Evidentc.Ir.IndexedProgram.toRust?_run`, `toWgsl?_run` |
| the checked lowerings succeed for `2×3 · 3×2` and `3×3 · 3×3` | `shipped_checked` |

`kernel_runWith` states the same for every array of that length, not only one written as two flat representations: the program leaves the input words followed by `flatProduct`, the product computed on the words, and `flatProduct_flat` identifies that with `(A * B).flat`.

## Negative controls

Decided by the kernel, each pinning the values it evaluates to (`ShapeIndexedMatmul/Controls.lean`):

- `mul_not_comm`: `[[1, 2], [3, 4]] * [[0, 1], [1, 0]] = [[2, 1], [4, 3]]`, and in the other order `[[3, 4], [1, 2]]`.
- `product_wraps`: `[[65536]] * [[65536]] = [[0]]` and `[[4294967295]] * [[4294967295]] = [[1]]`. The entries are not natural numbers.
- `column_major_differs`: the words `1, 2, 3, 4` and `5, 6, 7, 8` read row-major have the product `19, 22, 43, 50`; read column-major, `23, 31, 34, 46`. The layout is part of every statement about the flat form.
- `kernel_example`, `kernel_wrong_length`: the program of `2×3 · 3×2` on the words `1` to `12` and four words `99` leaves `58, 64, 139, 154` over the four; on 15 words it has no result.
- `mismatch_refused`: `kernelOf?` of `2×3` and `2×2` is the error `shape mismatch: the left matrix has 3 columns and the right one 2 rows`.
- `empty_shapes_refused`: the check of the lowerings refuses `0×3 · 3×2` and `2×3 · 3×0`, and accepts `2×0 · 0×2`.

In `check.sh`:

- `negative/MismatchedProduct.lean` must fail to elaborate with exactly one error, a missing `HMul (Matrix 2 3) (Matrix 2 2)`, after a matched product that elaborates.
- Four lines added to the vectors, each with a wrong product (not reduced modulo `2^32`; the product in the other order; the column-major reading; one word off by one), must each fail `check_vectors.py` with exactly one mismatch, at the added line.
- Six mutated copies must each make `vectors_cpu.rs` fail in exactly the comparisons that call the mutated function. In `matrix.rs`: the sum as a difference, the left entry read from column 0, the accumulator started at 1 (these fail the product and the identity products, which call it), and the diagonal of the identity set to 2 (the identity products only). In the emitted Rust: one operand of word 13 of `matmul_2x3_3x2`, and word 26 of `matmul_3x3_3x3` stored to word 25. None of these six is undetected; no other mutant was tried.
- `generate wesl-shape 2 3 2 2` must exit with 1 and print nothing.

## What the target type systems accept

Each row is a file under `negative/` compiled by `check.sh` with rustc 1.97.1 (stable, `--edition=2021`) or validated with naga-cli 30.0.2. The outcomes were observed, then pinned, each rejection with its number of errors and the locations of its diagnostics: a tool version that changes one fails the check. They say what these two tools do, not what the languages specify.

| Form | File | Observed |
|---|---|---|
| product of `Matrix<2, 3>` and `Matrix<3, 2>` | `matched.rs` | compiles; returns `[[58, 64], [139, 154]]` |
| product of `Matrix<2, 3>` and `Matrix<2, 2>` | `mismatch.rs` | rejected, one error, `E0308` (mismatched types: expected `3`, found `2`), at the argument; also with `--emit=metadata`, so by the type checker alone |
| flat storage `[u32; R * C]` over const parameters | `flat_generic.rs` | rejected: `generic parameters may not be used in const operations`, twice, at `R` and at `C`. This message has no error code |
| the same with `#![feature(generic_const_exprs)]` and the bound `where [(); R * C]:` that the feature asks for | `flat_generic_feature.rs` | rejected, one error, `E0554`: a feature attribute may not be used on the stable channel. Without the `where` clause rustc reports a second error, `unconstrained generic constant`, which has no code |
| result type `[[u32; C]; R1 + R2]` | `concat_generic.rs` | rejected with the same message, twice, at `R1` and at `R2`; no error code |
| a further parameter `R` and `const { assert!(R == R1 + R2) }` in the body, used with `R = 3` for `1 + 2` | `concat_assert_ok.rs` | compiles; returns the stacked rows |
| the same used with `R = 4` | `concat_assert_bad.rs` | passes `--emit=metadata` (exit code 0); rejected in a full build, one error, `E0080`, at the assertion, when the function is instantiated by the call |
| the same wrong use inside a generic library function that nothing calls | `concat_assert_uninstantiated.rs` | compiles as a library (exit code 0) |
| WGSL function with template parameters, `fn matmul<R, C>(…)` | `generic_fn.wgsl` | rejected by naga's parser: expected `(`, found `<` |
| WGSL parameter of type `array<u32>` | `runtime_array_param.wgsl` | rejected by naga's validator: a type that can't be passed into functions |
| WGSL parameter of type `array<u32, N>`, `N` an `override` declaration | `override_array_param.wgsl` | accepted by naga. The WGSL that naga writes for the module, `fn first(a: array<N>)`, is rejected by naga's parser |

Three points that the table alone does not make:

- **A rejection without an error code.** rustc reports the two computed-length forms with a plain `error:`. There is no code to pin, so `check.sh` pins the message and that the diagnostics carry no `E` code.
- **A check at compile time that is not a type error.** The inline const assertion rejects `R ≠ R1 + R2` before the program can run, but only when the function is instantiated for code generation. A type check alone (`--emit=metadata`, which is what `cargo check` asks for) accepts the wrong use. So does a full build of a library whose generic function makes the wrong use and is never called: the assertion is evaluated per instance, and a function with a parameter left open has none. The error then appears in whichever crate first instantiates it. The relation between the three parameters is checked by the compiler; it is not expressed in the type of `vstack`, whose signature accepts any `R`.
- **An acceptance that is not a capability.** The WGSL specification makes a fixed-size array constructible, and so passable to a function, only when its element count is a const-expression (its sections "Constructible Types" and "Fixed-Footprint Types"), which an `override` is not. naga 30.0.2 accepts the parameter anyway and cannot write the module back as WGSL that it parses. This is recorded as the behavior of one naga version. It was not checked against another WGSL implementation, and one `override` gives one shape per pipeline, not a function usable at two shapes.

WGSL's own matrix types do not apply: `matCxR<T>` has 2 to 4 columns and rows and a floating-point `T` (specification, "Matrix Types"), so there is no `u32` matrix and no shape outside that range.

### Constraints that cannot be expressed in the target types

With the pinned tools, on stable Rust and in WGSL as naga validates it:

- **The length of flat storage as a product of the dimensions**, `[u32; R * C]` in a Rust type with const parameters. Rejected. Alternative used: nested arrays `[[u32; C]; R]` in the const-generic type; for the flat layout itself, one function per shape with the length as a literal (`[u32; 16]`).
- **A shape computed by arithmetic**, `R1 + R2` rows in a Rust result type. Rejected. Alternative used: a further const parameter and an inline const assertion, which is a check at instantiation and not a type (see above); tested for the stacked rows only.
- **A WGSL function generic over the shape**: template parameters on a function, or an array parameter without a fixed length. Rejected. Alternative used: one function per shape.
- **Agreement of the inner dimensions in WGSL**, and that the 16 words of `matmul_2x3_3x2` are a `2×3` matrix, a `3×2` matrix and their product. The parameter type `ptr<function, array<u32, 16>>` carries the total length only. Alternative used: the shape check of the generator (`kernelOf?_ok_iff`), before any code exists.
- **Not expressible in either target, and not attempted**: the laws of the product. No type here says that `mul` is associative; that is a theorem about the model.

Expressible, for contrast: agreement of the inner dimensions of a product in Rust, by one const parameter in two types (`mismatch.rs`).

## Hypotheses

**H9: supported.** The signature `Matrix<R, K>::mul(&Matrix<K, C>) -> Matrix<R, C>` over nested arrays compiles on stable rustc 1.97.1. A call with mismatched inner dimensions is rejected by the type checker with `E0308`, and the matched call compiles. The model's product has the same result as the const-generic function on the 448 products of `generate vectors`, over seven shapes, and associativity and the identity laws are proven for the model (`Matrix.mul_assoc`, `Matrix.one_mul`, `Matrix.mul_one`). The limits: "accepts exactly matching inner dimensions" rests on one rejected and one accepted call and on Rust's rule that one const parameter has one value; the agreement with the model is a test on those vectors, not a theorem.

**H10: partly supported.** Each candidate has a recorded rejection and an alternative that is implemented and tested, as the hypothesis says. Of its three expectations, one held with a caveat about the form of the evidence, and two did not hold as written:

- *Held, with a caveat.* It expected rustc to reject the flat generic form. rustc does, and likewise the computed shape. The caveat: the rejection has no error code, so the pinned evidence is a message, the number of errors and their locations.
- *Did not hold as written.* It lists shape arithmetic among the constraints that cannot be expressed. In a type, on stable, it cannot. The constraint can still be checked at compile time, outside the type checker, by an inline const assertion (`E0080` at instantiation; nothing for a generic function that is never instantiated). Whether that counts as "expressed" depends on whether a check that `cargo check` does not run is acceptable; the experiment records both facts and does not decide.
- *Did not hold as written.* It expected naga to reject a shape-generic function. naga rejects template parameters and a runtime-sized array parameter. It accepts an array parameter whose length is an `override` declaration, which the specification's text excludes. As a statement about naga 30.0.2 that expectation is refuted for this form; as a statement about WGSL it is not, and the accepted module is not one that naga can write back.

Nothing that the plan expected to be rejected by rustc was accepted.

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `product_laws`, `flat_agrees_with_indexed`, `kernel_computes_product`, `shape_check_in_generator`, `lowered_denotes_model_rust`, `lowered_denotes_model_wesl`, `controls` |
| tested | `rust_output_parses`, `wesl_output_validates`, `reference_matches_python` (the vectors against Python's `int`), `const_generic_matches_model` and `lowered_rust_matches_model` (the compiled Rust against the vectors), `cpu_mutants`, `rust_mismatch_rejected`, `rust_shape_arithmetic`, `wgsl_shape_generic`, `generator_refuses_mismatch`, `lean_mismatch_rejected` |
| assumed | `rust_semantics_faithful`, `rust_printer_faithful`, `wgsl_semantics_faithful`, `wgsl_printer_faithful` |
| unknown | `const_generic_proven`, `gpu_values` |

The vectors are, for each of the shapes `(r, k, c)` = `(1, 1, 1)`, `(2, 3, 2)`, `(3, 3, 3)`, `(3, 2, 3)`, `(1, 4, 1)`, `(4, 1, 4)` and `(2, 2, 2)`: two zero matrices, two matrices of words `2^32 - 1`, two of words `2^16`, the words counted from 1, then 60 pairs of matrices from a xorshift32 sequence; 448 products. `generate vectors` computes each product from the model and prints it only after the program of that shape left the same words. A test over these inputs says nothing about other inputs; the theorems do.

The chain of evidence for the emitted per-shape functions is: model to flat representation (proven), flat representation to IR program (proven), IR program to target AST (proven by the lowering theorems of the shared library), target AST to the behavior of rustc and of a WGSL implementation (assumed; the Rust is also tested on the vectors, the WGSL is validated only). For the const-generic type the chain has one link, a test.

The static cost of the emitted functions (`cost.json`, compared with the generator's by `check.sh`) is, for `matmul_2x3_3x2`, 12 loads, 12 multiplications, 8 additions and 4 stores, and for `matmul_3x3_3x3`, 18, 27, 18 and 9. It is a count of the operations written, not a measurement of time.

## Not proven

- **The model is home-made.** `Matrix`, `sum`, the product and `one` are defined in this package. No theorem connects them to mathlib's `Matrix`, whose definitions they copy. What constrains them here: the entry formulas (`Matrix.mul_apply`, `Matrix.one_apply`, both by definition), associativity and the two identity laws, and the agreement of `sum` with a fold over a list (`sum_eq_foldr`). Distributivity over a matrix sum, transposes and every other law are not stated; there is no matrix addition.
- **The const-generic Rust is not proven.** `matrix.rs` is hand-written and tested on 448 products and on the products of 896 matrices with the identity. Nothing connects its text to the model for other inputs or other shapes (claim `const_generic_proven`, unknown). The per-shape functions are the ones with a proof, and they are a different text.
- **The program is proven for at most 64 input words.** `kernel_runWith_flat` needs `r * k + k * c ≤ 64`, because the names of the declarations (`w0`, `w1`, …) are proven distinct by evaluation up to that number (`names_nodup_max`), not for every number. The array must also have fewer than `2^32` words, a separate hypothesis: with `k = 0` the bound on the input words does not bound `r * c`.
- **That the lowering accepts a shape is proven for two shapes.** `shipped_checked` covers `2×3 · 3×2` and `3×3 · 3×3`. For any other shape the generator runs the check and refuses the program when it fails; the theorems `kernelRust_run` and `kernelWgsl_run` apply whenever it succeeds.
- **Empty shapes.** A shape with `r = 0` or `c = 0` has an empty product, and the check refuses its program (an array of length 0, or loads that nothing reads): no code is emitted for it. With `k = 0` the product is the zero matrix and the program stores the literal `0`. `Matrix 0 n` and `Matrix m 0` exist in the model and the laws hold for them.
- **Only the flat row-major layout is emitted.** The inputs and the output share one array, in that order. A column-major layout, separate arrays for the three matrices, an output that overlaps an input, and alignment or padding at a host and shader boundary are not treated. The program never writes an input word, so aliasing between input and output cannot arise in it; nothing is said about a caller that wants the product in place of an input.
- **No loops.** The emitted code is straight-line, with `r * k + k * c` loads and `r * c` stores: its size grows with the shape. A program with loops over the three indices is not written.
- **Dense storage only.** Nested and flat dense storage are compared. Sparse storage is a follow-up.
- **Integers modulo `2^32` only.** No floating-point matrix, no other word width, no signed entries. The laws proven here hold because the entries form a commutative ring; binary32 addition is not associative, and nothing here applies to it.
- **The probes are observations of two tool versions.** rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux. No nightly rustc was run, so what `generic_const_exprs` accepts is not recorded. The reading of the WGSL specification in the row on `override` is this experiment's and was not checked against a second implementation. WESL was not examined: the emitted text uses no WESL-only syntax, and no WESL linker is run.
- **The shape check of the generator is a property of one function.** `kernelOf?_ok_iff` is about `kernelOf?`. A caller of the emitted WGSL can still pass any 16 words; that they are a `2×3` and a `3×2` matrix is the caller's obligation.
- **Values on a GPU.** The WGSL is validated by naga and not run.

## Assumptions on the platform

- **Lean.** The theorems are about the definitions as the Lean kernel reads them. The vectors come from the definitions compiled by Lean to native code; `check_vectors.py` compares them with an independent computation in Python, which trusts Python's `int`.
- **Rust and WGSL.** That the evaluators of the Rust and WGSL ASTs agree with rustc and with the WGSL specification on the emitted subset, and that the printers print those ASTs, is assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `rust_printer_faithful`, `wgsl_printer_faithful`).

## Searched before writing

- mathlib (the copy pinned by `experiments/derive-rayleigh`, for Lean v4.19.0): `Matrix m n α` is `m → n → α` (`Mathlib/Data/Matrix/Defs.lean`), with `Matrix.mul_apply`, `Matrix.one_apply`, `Matrix.mul_assoc`, `Matrix.one_mul` and `Matrix.mul_one` (`Mathlib/Data/Matrix/Mul.lean`, `Mathlib/Data/Matrix/Diagonal.lean`), and `BitVec w` is a commutative ring there (`Mathlib/Data/BitVec.lean`). Used directly, this would give the laws at once. It is not used: the package would then depend on mathlib for five lemmas, and the definitions here are short. They take mathlib's names and argument order so that they can be replaced by it.
- Lean core v4.19.0: no matrix type and no sum over `Fin n`. `BitVec.mul_add`, `BitVec.mul_assoc`, `BitVec.mul_comm`, `BitVec.add_zero` and `BitVec.zero_add` are used, with `ac_rfl` for the sum.
- The shared evidentc library: no matrix or shape. `Evidentc.Ir.IndexedProgram` and its checked lowerings are reused unchanged.
- The other experiments: `dct-lifting` uses mathlib's `Matrix (Fin 8) (Fin 8) ℝ` for an orthogonality proof and lists of rows of integers for filter matrices (`rowsOf`); `iterative-refinement` has a fixed `2×2` system in binary32. Neither has a product indexed by shape over words, and neither is reused. The proof that a list of distinct names is looked up correctly follows the pattern of `heat-grid` (`names_nodup`), restated here for an environment built by loads.

## Running

```
bash experiments/shape-indexed-matmul/check.sh
```

`check.sh` builds evident-std, evidentc and this package (no mathlib, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), compares the vectors with Python, checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, runs the probes of `negative/`, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`), naga-cli 30.0.2 and python3. `out/` and `.lake/` are build output and are not committed.
