// Tests the Rust of experiments/shape-indexed-matmul on the CPU: the hand-written
// const-generic type (crate `matrix`, built from matrix.rs) and the per-shape functions
// lowered from the IR (crate `shape_indexed_matmul`, built from the emitted
// out/shape_indexed_matmul.rs).
//
// Usage: vectors_cpu VECTORS_FILE
//
// Every line of `lake exe generate vectors` is `r k c a… b… = c…` (decimal u32 words): an
// r×k matrix, a k×c matrix and their product in the Lean model, each in row-major order.
//
// 1. `const-generic product`: Matrix<R, K>::mul(&Matrix<K, C>) must return the product, for
//    the shape of each line. The shapes are the instances written in `SHAPES` below; a line
//    of another shape is an input error.
// 2. `identity products`: for both matrices of each line, the product with the identity
//    matrix on the left and on the right must return the matrix.
// 3. `lowered NAME`: for the lines of the two shipped shapes, the function NAME of the
//    emitted file, on an array of the two matrices followed by r * c words 0xdeadbeef, must
//    leave the two matrices followed by the product.
//
// Each comparison prints `LABEL: N compared, K mismatches`, so that check.sh can require
// that a mutant fails in exactly the comparisons that call the mutated function. A test, not
// a proof.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage or input error.
use std::process::exit;

use matrix::Matrix;
use shape_indexed_matmul::{matmul_2x3_3x2, matmul_3x3_3x3};

const FILLER: u32 = 0xdeadbeef;

fn nested<const R: usize, const C: usize>(words: &[u32]) -> Matrix<R, C> {
    assert_eq!(words.len(), R * C);
    let mut out = [[0u32; C]; R];
    for i in 0..R {
        for j in 0..C {
            out[i][j] = words[i * C + j];
        }
    }
    Matrix(out)
}

/// Mismatches of the product, and of the four products with the identity matrix.
fn compare<const R: usize, const K: usize, const C: usize>(
    a: &[u32],
    b: &[u32],
    want: &[u32],
) -> (u64, u64) {
    let a: Matrix<R, K> = nested(a);
    let b: Matrix<K, C> = nested(b);
    let want: Matrix<R, C> = nested(want);
    let product = u64::from(a.mul(&b) != want);
    let identity = u64::from(Matrix::<R, R>::identity().mul(&a) != a || a.mul(&Matrix::<K, K>::identity()) != a)
        + u64::from(Matrix::<K, K>::identity().mul(&b) != b || b.mul(&Matrix::<C, C>::identity()) != b);
    (product, identity)
}

fn lowered<const N: usize>(f: fn(&mut [u32; N]), inputs: &[u32], want: &[u32]) -> u64 {
    let mut state = [FILLER; N];
    state[..inputs.len()].copy_from_slice(inputs);
    f(&mut state);
    u64::from(state[..inputs.len()] != *inputs || state[inputs.len()..] != *want)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[1]);
        exit(2)
    });
    let (mut products, mut product_bad, mut identity_bad) = (0u64, 0u64, 0u64);
    let mut low = [(0u64, 0u64); 2];
    for (n, line) in text.lines().enumerate() {
        let bad = |why: &str| -> ! {
            eprintln!("line {}: {why}: {line}", n + 1);
            exit(2)
        };
        let Some((left, right)) = line.split_once(" = ") else { bad("no ` = `") };
        let parse = |s: &str| -> Vec<u32> {
            s.split(' ').map(|w| w.parse().unwrap_or_else(|_| bad("not a u32 word"))).collect()
        };
        let (left, want) = (parse(left), parse(right));
        if left.len() < 3 {
            bad("no shape");
        }
        let (r, k, c) = (left[0] as usize, left[1] as usize, left[2] as usize);
        if left.len() != 3 + r * k + k * c || want.len() != r * c {
            bad("wrong number of words for the shape");
        }
        let (a, b) = left[3..].split_at(r * k);
        // SHAPES: the instances of the one generic function.
        let (p, i) = match (r, k, c) {
            (1, 1, 1) => compare::<1, 1, 1>(a, b, &want),
            (2, 3, 2) => compare::<2, 3, 2>(a, b, &want),
            (3, 3, 3) => compare::<3, 3, 3>(a, b, &want),
            (3, 2, 3) => compare::<3, 2, 3>(a, b, &want),
            (1, 4, 1) => compare::<1, 4, 1>(a, b, &want),
            (4, 1, 4) => compare::<4, 1, 4>(a, b, &want),
            (2, 2, 2) => compare::<2, 2, 2>(a, b, &want),
            _ => bad("no instance for this shape"),
        };
        products += 1;
        product_bad += p;
        identity_bad += i;
        match (r, k, c) {
            (2, 3, 2) => {
                low[0].0 += 1;
                low[0].1 += lowered(matmul_2x3_3x2, &left[3..], &want);
            }
            (3, 3, 3) => {
                low[1].0 += 1;
                low[1].1 += lowered(matmul_3x3_3x3, &left[3..], &want);
            }
            _ => {}
        }
    }
    println!("const-generic product: {products} compared, {product_bad} mismatches");
    println!("identity products: {} compared, {identity_bad} mismatches", 2 * products);
    println!("lowered matmul_2x3_3x2: {} compared, {} mismatches", low[0].0, low[0].1);
    println!("lowered matmul_3x3_3x3: {} compared, {} mismatches", low[1].0, low[1].1);
    if products == 0 || low[0].0 == 0 || low[1].0 == 0 {
        eprintln!("no vectors for a comparison");
        exit(2);
    }
    if product_bad + identity_bad + low[0].1 + low[1].1 != 0 {
        exit(1);
    }
}
