// Control of mismatch.rs: must compile and run. The product of a 2×3 and a 3×2 matrix
// type-checks and has the values of ShapeIndexedMatmul.kernel_example.
use matrix::Matrix;

fn main() {
    let a = Matrix::<2, 3>([[1, 2, 3], [4, 5, 6]]);
    let b = Matrix::<3, 2>([[7, 8], [9, 10], [11, 12]]);
    let c: Matrix<2, 2> = a.mul(&b);
    assert_eq!(c, Matrix([[58, 64], [139, 154]]));
    println!("matched product: {:?}", c.0);
}
