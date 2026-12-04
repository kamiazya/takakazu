// Matrices of u32 words (integers modulo 2^32) whose shape is part of the type. Written by
// hand for experiments/shape-indexed-matmul: the Rust AST of the shared library has no const
// parameters, so this text is not printed from a proven AST. It is tested against the Lean
// model (vectors_cpu.rs); nothing is proven about it.

/// An `R × C` matrix, stored as `R` rows of `C` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Matrix<const R: usize, const C: usize>(pub [[u32; C]; R]);

impl<const R: usize, const K: usize> Matrix<R, K> {
    /// The product with a matrix of `K` rows: entry `(i, j)` is the sum over `l` of
    /// `self[i][l] * rhs[l][j]`, modulo 2^32. The number of columns of `self` and the number
    /// of rows of `rhs` are the same const parameter `K`, so a product of mismatched shapes
    /// does not type-check.
    pub fn mul<const C: usize>(&self, rhs: &Matrix<K, C>) -> Matrix<R, C> {
        let mut out = [[0u32; C]; R];
        for i in 0..R {
            for j in 0..C {
                let mut acc = 0u32;
                for l in 0..K {
                    acc = acc.wrapping_add(self.0[i][l].wrapping_mul(rhs.0[l][j]));
                }
                out[i][j] = acc;
            }
        }
        Matrix(out)
    }
}

impl<const N: usize> Matrix<N, N> {
    /// The identity matrix: 1 on the diagonal, 0 elsewhere.
    pub fn identity() -> Self {
        let mut out = [[0u32; N]; N];
        for i in 0..N {
            out[i][i] = 1;
        }
        Matrix(out)
    }
}

/// The rows of `a` followed by the rows of `b`. The number of rows of the result, `R1 + R2`,
/// cannot be written in the result type on stable Rust (negative/concat_generic.rs), so it is
/// a further const parameter `R`, and the body asserts `R == R1 + R2` in an inline const: a
/// use with another `R` is rejected when the function is instantiated for code generation
/// (negative/concat_assert_bad.rs), not by the type checker.
pub fn vstack<const R1: usize, const R2: usize, const R: usize, const C: usize>(
    a: &Matrix<R1, C>,
    b: &Matrix<R2, C>,
) -> Matrix<R, C> {
    const { assert!(R == R1 + R2) };
    let mut out = [[0u32; C]; R];
    out[..R1].copy_from_slice(&a.0);
    out[R1..].copy_from_slice(&b.0);
    Matrix(out)
}
