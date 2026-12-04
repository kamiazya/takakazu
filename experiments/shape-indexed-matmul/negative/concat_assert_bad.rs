// Probe: one row stacked on two rows, with a result of four rows. check.sh records what rustc
// reports for it with and without code generation.
use matrix::{vstack, Matrix};

fn main() {
    let a = Matrix::<1, 2>([[1, 2]]);
    let b = Matrix::<2, 2>([[3, 4], [5, 6]]);
    let c: Matrix<4, 2> = vstack(&a, &b);
    println!("{:?}", c.0);
}
