import ShapeIndexedMatmul
import Evidentc

/-!
Generator. The model is `ShapeIndexedMatmul.Matrix`, matrices indexed by their shape over
the integers modulo `2^32`. The Rust and WESL functions are printed from the ASTs that the
checked lowerings of the evidentc library produce from the indexed program
`ShapeIndexedMatmul.kernel r k c`, one function per shape. The const-generic Rust type of
this experiment (`matrix.rs`) is written by hand and is not printed here.

Usage:

```
generate (rust | wesl | vectors | manifest | cost | check SPEC)
generate wesl-shape R K K' C
```

`rust` and `wesl` print the functions of the shipped shapes (`ShapeIndexedMatmul.shipped`).
`wesl-shape` prints the WESL function for the product of an `R × K` and a `K' × C` matrix; it
prints nothing and exits with 1 when `K ≠ K'` (`ShapeIndexedMatmul.kernelOf?`) or when the
checked lowering refuses the program. `vectors` prints one line per product,
`r k c a… b… = c…` with the words in row-major order, computed from the model, and fails
unless the program of the shape leaves the same words. `SPEC` is `claim=level,claim=level`
(level `proven` or `tested`).
-/

open ShapeIndexedMatmul Evidentc

/-- The name of the emitted function of a shape. -/
def fnName (r k c : Nat) : String := s!"matmul_{r}x{k}_{k}x{c}"

/-- The shapes of the test vectors: the shipped ones, and others that only the const-generic
Rust type is tested on. -/
def vectorShapes : List (Nat × Nat × Nat) :=
  [(1, 1, 1), (2, 3, 2), (3, 3, 3), (3, 2, 3), (1, 4, 1), (4, 1, 4), (2, 2, 2)]

/-- The pseudo-random pairs of inputs per shape. -/
def randomPerShape : Nat := 60

/-- The inputs of the test vectors of one shape, as the words of the two matrices: edge cases
(zeros, every word `2^32 - 1`, every word `2^16`, whose products wrap to `0`, and the words
counted from `1`), then words of a xorshift32 sequence. -/
def vectorInputs (r k c : Nat) : List (List Word × List Word) :=
  let const (n : Nat) (v : Word) := List.replicate n v
  let count (n from' : Nat) : List Word := (List.range n).map fun i => BitVec.ofNat 32 (from' + i)
  let edges := [(const (r * k) 0, const (k * c) 0),
    (const (r * k) 0xffffffff, const (k * c) 0xffffffff),
    (const (r * k) 65536, const (k * c) 65536),
    (count (r * k) 1, count (k * c) (r * k + 1))]
  let next32 (x : Word) : Word :=
    let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 17); x ^^^ (x <<< 5)
  let rec words : Nat → Word → List Word × Word
    | 0, x => ([], x)
    | n + 1, x => let y := next32 x; let (ws, z) := words n y; (y :: ws, z)
  let rec go : Nat → Word → List (List Word × List Word)
    | 0, _ => []
    | n + 1, x =>
      let (a, y) := words (r * k) x
      let (b, z) := words (k * c) y
      (a, b) :: go n z
  edges ++ go randomPerShape (0x2545F491 + BitVec.ofNat 32 (r * 100 + k * 10 + c))

/-- The words of the product of the model, on the row-major words of the two matrices. -/
def modelProduct (r k c : Nat) (a b : List Word) : List Word :=
  (Matrix.ofFlat r k a * Matrix.ofFlat k c b).flat

/-- The vectors: shape, inputs and the product of the model. -/
def vectors : List ((Nat × Nat × Nat) × List Word × List Word × List Word) :=
  vectorShapes.flatMap fun (r, k, c) =>
    (vectorInputs r k c).map fun (a, b) => ((r, k, c), a, b, modelProduct r k c a b)

/-- The words that the program leaves in place of `r * c` filler words. -/
def programProduct (r k c : Nat) (a b : List Word) : Option (List Word) :=
  ((kernel r k c).run (a ++ b ++ List.replicate (r * c) 0xdeadbeef)).bind fun s =>
    if s.take (r * k + k * c) = a ++ b then some (s.drop (r * k + k * c)) else none

/-- The number of vectors of a shape. -/
def countOf (s : Nat × Nat × Nat) : Nat := (vectors.filter fun v => v.1 = s).length

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @Matrix.mul_assoc
example := @Matrix.one_mul
example := @Matrix.mul_one
example := @Matrix.mul_apply
example := @Matrix.one_apply
example := @Matrix.flat_length
example := @Matrix.getElem?_flat
example := @Matrix.ofFlat_flat
example := @Matrix.flat_ofFlat
example := @kernel_runWith
example := @flatProduct_flat
example := @kernel_runWith_flat
example := @names_nodup
example := @kernelOf?_ok_iff
example := @kernelOf?_eq
example := @shipped_checked
example := @kernelRust_run
example := @kernelWgsl_run
example := @mul_not_comm
example := @product_wraps
example := @column_major_differs
example := @kernel_example
example := @kernel_wrong_length
example := @mismatch_refused
example := @empty_shapes_refused
example := @Evidentc.Ir.IndexedProgram.toRust?_run
example := @Evidentc.Ir.IndexedProgram.toWgsl?_run
example := @Evidentc.Ir.IndexedProgram.toWgsl?_noConstArith

def shippedText : String :=
  " and ".intercalate (shipped.map fun (r, k, c) => s!"{r}×{k} · {k}×{c}")

def claims : List Claim := [
  ⟨"product_laws", .proven,
    "ShapeIndexedMatmul.Matrix.mul_assoc, ShapeIndexedMatmul.Matrix.one_mul, ShapeIndexedMatmul.Matrix.mul_one, ShapeIndexedMatmul.Matrix.mul_apply, ShapeIndexedMatmul.Matrix.one_apply",
    "for the matrices of this experiment, ShapeIndexedMatmul.Matrix m n, the functions from Fin m and Fin n to BitVec 32 (the integers modulo 2^32, with wrapping + and *), with the product (A * B) i k = the sum over j of A i j * B j k and the identity matrix with 1 on the diagonal and 0 elsewhere: (A * B) * C = A * (B * C) for every l×m matrix A, m×n matrix B and n×o matrix C; one m * A = A and A * one n = A for every m×n matrix A. The product is defined only for a left matrix whose number of columns is the number of rows of the right one: a mismatched product does not elaborate (lean_mismatch_rejected). The definition is this experiment's own, with the names of mathlib's Matrix; no theorem connects it to mathlib"⟩,
  ⟨"flat_agrees_with_indexed", .proven,
    "ShapeIndexedMatmul.Matrix.getElem?_flat, ShapeIndexedMatmul.Matrix.flat_length, ShapeIndexedMatmul.Matrix.ofFlat_flat, ShapeIndexedMatmul.Matrix.flat_ofFlat",
    "the flat row-major representation of an m×n matrix A is a list of m * n words whose word i * n + j is the entry A i j, for every i < m and j < n; reading a matrix back from its flat representation gives the matrix; and every list of m * n words is the flat representation of the matrix read from it. The reading is row-major; the column-major reading of the same words is another matrix (ShapeIndexedMatmul.column_major_differs)"⟩,
  ⟨"kernel_computes_product", .proven,
    "ShapeIndexedMatmul.kernel_runWith_flat (with ShapeIndexedMatmul.kernel_runWith, ShapeIndexedMatmul.flatProduct_flat, ShapeIndexedMatmul.names_nodup)",
    s!"for every r, k, c with r * k + k * c ≤ {maxWords} and r * k + k * c + r * c < 2^32, every r×k matrix A, every k×c matrix B and every list out of r * c words, the indexed program ShapeIndexedMatmul.kernel r k c, run on the array A.flat ++ B.flat ++ out, leaves A.flat ++ B.flat ++ (A * B).flat, under every behavior of an access out of range, so no access of it is out of range. Says nothing about shapes with more than {maxWords} input words (the names of the declarations are proven distinct by evaluation up to that number), and nothing about whether the check of the lowerings accepts a shape (ShapeIndexedMatmul.shipped_checked proves it for the shipped shapes only)"⟩,
  ⟨"shape_check_in_generator", .proven,
    "ShapeIndexedMatmul.kernelOf?_ok_iff, ShapeIndexedMatmul.kernelOf?_eq, ShapeIndexedMatmul.mismatch_refused",
    "ShapeIndexedMatmul.kernelOf? a b, from which `generate wesl-shape` prints, returns a program exactly when the number of columns of a equals the number of rows of b, and that program is ShapeIndexedMatmul.kernel of the three dimensions; for 2×3 · 2×2 it returns the error `shape mismatch: the left matrix has 3 columns and the right one 2 rows`. This is a property of the generator's function, not of the emitted WGSL, whose types carry only the length of the array"⟩,
  ⟨"lowered_denotes_model_rust", .proven,
    "ShapeIndexedMatmul.kernelRust_run, ShapeIndexedMatmul.shipped_checked, Evidentc.Ir.IndexedProgram.toRust?_run",
    s!"whenever the checked lowering of ShapeIndexedMatmul.kernel r k c succeeds, r * k + k * c ≤ {maxWords} and r * k + k * c + r * c < 2^32: the Rust AST of the function, under Evidentc.Rust.IndexedFnDef.run, leaves A.flat ++ B.flat ++ (A * B).flat in an array that holds A.flat ++ B.flat and then r * c words; the lowerings succeed for the shipped shapes {shippedText}. This is about the per-shape functions printed by `generate rust`, not about the const-generic Rust type of matrix.rs"⟩,
  ⟨"lowered_denotes_model_wesl", .proven,
    "ShapeIndexedMatmul.kernelWgsl_run, ShapeIndexedMatmul.shipped_checked, Evidentc.Ir.IndexedProgram.toWgsl?_run, Evidentc.Ir.IndexedProgram.toWgsl?_noConstArith",
    s!"whenever the checked lowering of ShapeIndexedMatmul.kernel r k c succeeds, r * k + k * c ≤ {maxWords} and r * k + k * c + r * c < 2^32: the WGSL AST of the function, under Evidentc.Wgsl.IndexedFnDef.run for every outcome of an out-of-bounds access, leaves A.flat ++ B.flat ++ (A * B).flat in an array that holds A.flat ++ B.flat and then r * c words; the lowerings succeed for the shipped shapes {shippedText}; no + or * of the WGSL functions is a const-expression. This is about the per-shape functions printed by `generate wesl`"⟩,
  ⟨"controls", .proven,
    "ShapeIndexedMatmul.mul_not_comm, ShapeIndexedMatmul.product_wraps, ShapeIndexedMatmul.column_major_differs, ShapeIndexedMatmul.kernel_example, ShapeIndexedMatmul.kernel_wrong_length, ShapeIndexedMatmul.empty_shapes_refused",
    "decided by the kernel on concrete inputs. The product is not commutative: [[1, 2], [3, 4]] * [[0, 1], [1, 0]] = [[2, 1], [4, 3]] and the product in the other order is [[3, 4], [1, 2]]. The entries wrap: [[65536]] * [[65536]] = [[0]] and [[4294967295]] * [[4294967295]] = [[1]]. The words 1, 2, 3, 4 and 5, 6, 7, 8 read row-major have the product 19, 22, 43, 50 and read column-major the product 23, 31, 34, 46. The program of 2×3 · 3×2 on the words 1 to 12 followed by four words 99 leaves the words 1 to 12 followed by 58, 64, 139, 154, and has no result on an array of 15 words. The check of the lowerings refuses the shapes 0×3 · 3×2 and 2×3 · 3×0 and accepts 2×0 · 0×2"⟩,
  ⟨"rust_semantics_faithful", .assumed,
    "Rust reference (Array and slice indexing expressions, Assignment expressions, let statements) and the documentation of the u32 methods of the Rust standard library",
    "Evidentc.Rust.IndexedFnDef.run agrees with rustc on the emitted subset: a parameter &mut [u32; N], let bindings of its words read as state[k] with a literal k, the u32 methods wrapping_add and wrapping_mul (modulo 2^32) on a receiver that reads a variable, and assignments state[k] = v to single words; an index out of range panics"⟩,
  ⟨"rust_printer_faithful", .assumed,
    "none: Evidentc.Rust.IndexedFnDef.print is not proven to print text that parses back to the same AST",
    "the printed Rust functions are the ASTs that the proofs are about; check.sh only checks that rustc parses and type-checks the printed file"⟩,
  ⟨"wgsl_semantics_faithful", .assumed,
    "WGSL specification (W3C, https://www.w3.org/TR/WGSL/): Arithmetic Expressions and Integer Types for u32 + and * (modulo 2^32), const Expressions, Array Types, Reference and Pointer Types and Address Spaces for ptr<function, array<u32, N>>, Indirection Expression, Array Access Expression, Out-of-Bounds Access, let Declarations, Simple Assignment",
    "Evidentc.Wgsl.IndexedFnDef.run agrees with WGSL on the emitted subset: a parameter ptr<function, array<u32, N>>, let declarations of the words read as (*state)[e] with a u32 literal e, u32 + and * modulo 2^32 with an operand that reads a variable (not a const-expression), and assignments (*state)[e] = v to single words; an access out of range has one of the outcomes that WGSL allows, which the semantics takes as a parameter"⟩,
  ⟨"wgsl_printer_faithful", .assumed,
    "none: Evidentc.Wgsl.IndexedFnDef.print is not proven to print text that parses back to the same AST",
    "the printed WESL functions are the ASTs that the proofs are about; check.sh only checks that naga parses and validates the printed file"⟩,
  ⟨"const_generic_proven", .unknown,
    "none: matrix.rs is written by hand; the Rust AST of the shared library has no const parameters, so the text cannot be printed from it, and no theorem is about it",
    "that the const-generic product of matrix.rs equals the model for every shape and every input is not proven; const_generic_matches_model records the test"⟩,
  ⟨"rust_output_parses", .tested,
    "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`, with rustc 1.97.1 on x86_64 Linux",
    "the emitted Rust file parses and type-checks without warnings on the rustc used"⟩,
  ⟨"wesl_output_validates", .tested,
    "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate wesl` and on `generate wesl-shape 1 4 4 1`",
    "the emitted WESL uses no WESL-only syntax and parses and validates as a WGSL module with the naga version used. Says nothing about other WGSL implementations or about the values computed on a GPU"⟩,
  ⟨"reference_matches_python", .tested,
    "check_vectors.py: the product of nested lists of Python's int, reduced modulo 2^32, against `generate vectors`; 4 added lines with a wrong product (not reduced, the product in the other order, the column-major reading, one word off by one) each fail it with exactly one mismatch, at the added line",
    s!"the product of the model, ShapeIndexedMatmul.Matrix.mul evaluated by compiled Lean, equals the Python implementation on {vectors.length} products, 0 mismatches, of the shapes (r, k, c) = {vectorShapes}; and `generate vectors` printed them only after the program ShapeIndexedMatmul.kernel of each shape left the same words on each"⟩,
  ⟨"const_generic_matches_model", .tested,
    "vectors_cpu.rs against `generate vectors`, on matrix.rs compiled with rustc 1.97.1 on x86_64 Linux (-O)",
    s!"the hand-written const-generic product Matrix<R, K>::mul(&Matrix<K, C>) -> Matrix<R, C> over nested arrays [[u32; C]; R] equals the model on the {vectors.length} products of `generate vectors` (0 mismatches), each shape instantiated from the one generic function; the products with the identity matrix on both sides return the matrix on the {2 * vectors.length} matrices of those vectors (0 mismatches). Tested on these inputs only: nothing is proven about matrix.rs"⟩,
  ⟨"lowered_rust_matches_model", .tested,
    "vectors_cpu.rs against `generate vectors`, on `generate rust` compiled with rustc 1.97.1 on x86_64 Linux (-O)",
    s!"the per-shape Rust functions lowered from the IR, on an array of the two inputs followed by filler words, leave the inputs and the product of the model: matmul_2x3_3x2 on its {countOf (2, 3, 2)} vectors (0 mismatches) and matmul_3x3_3x3 on its {countOf (3, 3, 3)} vectors (0 mismatches)"⟩,
  ⟨"cpu_mutants", .tested,
    "check.sh: mutated copies of matrix.rs and of the emitted Rust, compiled with rustc 1.97.1 on x86_64 Linux",
    "each of the 6 mutated copies makes vectors_cpu.rs fail, with mismatches in exactly the comparisons that call the mutated function: in matrix.rs, the sum replaced by a difference, the left entry read from column 0 and the accumulator started at 1 (the const-generic product and the identity products, which call it), and the diagonal of the identity set to 2 (the identity products only); in the emitted Rust, one operand of the first product of word 13 of matmul_2x3_3x2, and the word 26 of matmul_3x3_3x3 stored to word 25 (the comparison of that function only). No mutant of these six is undetected; other mutants were not tried"⟩,
  ⟨"rust_mismatch_rejected", .tested,
    "check.sh: rustc 1.97.1 on x86_64 Linux (--edition=2021) on negative/mismatch.rs and negative/matched.rs, each linked with matrix.rs",
    "observed. A product of a Matrix<2, 3> and a Matrix<2, 2> is rejected (1 error, error codes: E0308; mismatched types, expected `3`, found `2`), also by the type checker alone, without code generation (--emit=metadata, error codes: E0308); the same product with a Matrix<3, 2> on the right compiles and returns [[58, 64], [139, 154]]. Observed on this rustc only"⟩,
  ⟨"rust_shape_arithmetic", .tested,
    "check.sh: rustc 1.97.1 on x86_64 Linux (--edition=2021) on negative/flat_generic.rs, negative/flat_generic_feature.rs, negative/concat_generic.rs, negative/concat_assert_bad.rs, negative/concat_assert_ok.rs and negative/concat_assert_uninstantiated.rs",
    "observed, not predicted. Flat storage [u32; R * C] in a type with const parameters R and C is rejected with the message `generic parameters may not be used in const operations` (flat storage, 2 errors, one for each parameter, error codes: none); so is a result type [[u32; C]; R1 + R2] (computed shape, 2 errors, error codes: none). With #![feature(generic_const_exprs)] and the where clause [(); R * C]: that the feature asks for, the flat storage is rejected because a feature attribute may not be used on the stable channel, and for nothing else (feature attribute, 1 error, error codes: E0554). The alternative for a computed shape, a further const parameter R with the inline const assertion R == R1 + R2 in the body of vstack, compiles; a use with R = 4 for R1 + R2 = 3 passes the type checker alone (--emit=metadata exits with 0) and is rejected when the function is instantiated for code generation (inline const assertion, 1 error, error codes: E0080); the use with R = 3 compiles and returns the stacked rows; and a generic library function that makes the wrong use for every number of columns and that nothing calls is never instantiated, so a full library build accepts it (uninstantiated, rustc exits with 0). Observed on this rustc only"⟩,
  ⟨"wgsl_shape_generic", .tested,
    "check.sh: naga --input-kind wgsl (naga-cli 30.0.2) on negative/generic_fn.wgsl, negative/runtime_array_param.wgsl and negative/override_array_param.wgsl",
    "observed, not predicted. A function with template parameters, fn matmul<R, C>(...), is rejected by the parser (expected `(`, found \"<\"; naga exits with 1); a parameter of the runtime-sized type array<u32> is rejected by the validator (a type that can't be passed into functions; naga exits with 255); a parameter of type array<u32, N> with N an override declaration is accepted (naga exits with 0), and the WGSL that this naga writes for that module, fn first(a: array<N>), is rejected by its own parser (naga exits with 1). The WGSL specification makes a fixed-size array constructible, and so passable to a function, only when its element count is a const-expression (Constructible Types, Fixed-Footprint Types): the acceptance is a behavior of this naga version, not checked against another implementation"⟩,
  ⟨"generator_refuses_mismatch", .tested,
    "check.sh: `generate wesl-shape 2 3 2 2` and `generate wesl-shape 2 3 3 2`",
    "the generator prints nothing for 2×3 · 2×2 (exit code 1), with the message of ShapeIndexedMatmul.mismatch_refused, and prints the function matmul_2x3_3x2 of `generate wesl` for 2×3 · 3×2 (exit code 0)"⟩,
  ⟨"lean_mismatch_rejected", .tested,
    "check.sh: lake env lean (Lean 4.19.0) on negative/MismatchedProduct.lean",
    "the product of a Matrix 2 3 and a Matrix 2 2 does not elaborate: the file fails with exactly 1 error, failed to synthesize HMul (Matrix 2 3) (Matrix 2 2), at its last declaration; the product of a Matrix 2 3 and a Matrix 3 2 before it elaborates"⟩,
  ⟨"gpu_values", .unknown, "none",
    "the emitted WGSL is validated, not run: the values it computes on a GPU are not tested"⟩
  ]

def rustText (fns : List Rust.IndexedFnDef) : String :=
  "//! Products of matrices of u32 words (integers modulo 2^32), one function per shape.\n" ++
  "//! Generated by takakazu; do not edit.\n//!\n" ++
  "//! The function matmul_RxK_KxC takes an array of R * K + K * C + R * C words: an R×K matrix,\n" ++
  "//! a K×C matrix and R * C further words, each matrix in row-major order. It leaves the two\n" ++
  "//! matrices and writes their product, in row-major order, over the further words. Lean\n" ++
  "//! theorem ShapeIndexedMatmul.kernelRust_run: the Rust AST of each function does so on every\n" ++
  "//! array, and no index is out of range.\n\n" ++
  "\n\n".intercalate (fns.map (·.print)) ++ "\n"

def weslText (fns : List Wgsl.IndexedFnDef) : String :=
  "// Products of matrices of u32 words (integers modulo 2^32), one function per shape.\n" ++
  "// Generated by takakazu; do not edit.\n//\n" ++
  "// The function matmul_RxK_KxC takes a pointer to an array of R * K + K * C + R * C words: an\n" ++
  "// R×K matrix, a K×C matrix and R * C further words, each matrix in row-major order. It\n" ++
  "// leaves the two matrices and writes their product, in row-major order, over the further\n" ++
  "// words. Lean theorem ShapeIndexedMatmul.kernelWgsl_run: the WGSL AST of each function does\n" ++
  "// so on every array, and no index is out of range.\n" ++
  "\n\n".intercalate (fns.map (·.print)) ++ "\n"

def lowerRust (shapes : List (Nat × Nat × Nat)) : Except String (List Rust.IndexedFnDef) :=
  shapes.mapM fun (r, k, c) => (kernel r k c).toRust? (fnName r k c) stateName

def lowerWgsl (shapes : List (Nat × Nat × Nat)) : Except String (List Wgsl.IndexedFnDef) :=
  shapes.mapM fun (r, k, c) => (kernel r k c).toWgsl? (fnName r k c) stateName

def costMember (depth : Nat) (rs : List Rust.IndexedFnDef) (ws : List Wgsl.IndexedFnDef) : String :=
  Cost.manifestMember depth (rs.map Cost.ofRustIndexed) (ws.map Cost.ofWgslIndexed)

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "product_laws" | "flat_agrees_with_indexed" | "lean_mismatch_rejected" =>
    some (.shared, .model)
  | "kernel_computes_product" | "shape_check_in_generator" | "controls" =>
    some (.shared, .lowering)
  | "lowered_denotes_model_rust" => some (.rust, .lowering)
  | "lowered_denotes_model_wesl" => some (.wesl, .lowering)
  | "rust_mismatch_rejected" | "rust_shape_arithmetic" => some (.rust, .linking)
  | "const_generic_proven" | "const_generic_matches_model" | "lowered_rust_matches_model" =>
    some (.rust, .execution)
  | "wgsl_shape_generic" | "generator_refuses_mismatch" => some (.wesl, .printing)
  | _ => none

#guard Report.allPlaced places claims

def manifest (cost : String) : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "products of matrices indexed by their shape, over the integers modulo 2^32"),
    ("shipped_shapes", Json.str shippedText),
    ("layout", Json.str "one array of r * k + k * c + r * c u32 words: the r×k matrix, the k×c matrix and their product, each in row-major order (entry (i, j) of an m×n matrix is word i * n + j)"),
    ("cost", cost),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def usage : String :=
  "usage: generate (rust | wesl | vectors | manifest | cost | check SPEC) | generate wesl-shape R K K' C"

def words (ws : List Word) : String := " ".intercalate (ws.map (toString ·.toNat))

def main (args : List String) : IO UInt32 := do
  let lowered : Except String _ := do pure (← lowerRust shipped, ← lowerWgsl shipped)
  let (rs, ws) ← match lowered with
    | .ok r => pure r
    | .error e => IO.eprintln s!"the checked lowering refused a program: {e}"; return 1
  match args with
  | ["rust"] => IO.print (rustText rs); pure 0
  | ["wesl"] => IO.print (weslText ws); pure 0
  | ["wesl-shape", r, k, k', c] =>
    match r.toNat?, k.toNat?, k'.toNat?, c.toNat? with
    | some r, some k, some k', some c =>
      match kernelOf? ⟨r, k⟩ ⟨k', c⟩ with
      | .error e => IO.eprintln s!"{e}; nothing generated"; pure 1
      | .ok p =>
        match p.toWgsl? (fnName r k c) stateName with
        | .error e => IO.eprintln s!"the checked lowering refused the program: {e}"; pure 1
        | .ok f => IO.println f.print; pure 0
    | _, _, _, _ => IO.eprintln usage; pure 2
  | ["vectors"] =>
    for ((r, k, c), a, b, m) in vectors do
      unless programProduct r k c a b = some m do
        IO.eprintln s!"the program of {r}×{k} · {k}×{c} differs from the model on {words a} | {words b}"
        return 1
      IO.println s!"{r} {k} {c} {words a} {words b} = {words m}"
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept (manifest (costMember 1 rs ws))); pure 0
  | ["cost"] => IO.println (costMember 0 rs ws); pure 0
  | ["check", spec] => runCheck claims spec
  | _ => IO.eprintln usage; pure 2
