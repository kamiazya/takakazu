// Control of concat_assert_bad.rs: must compile and run. One row stacked on two rows is three
// rows.
use matrix::{vstack, Matrix};

fn main() {
    let a = Matrix::<1, 2>([[1, 2]]);
    let b = Matrix::<2, 2>([[3, 4], [5, 6]]);
    let c: Matrix<3, 2> = vstack(&a, &b);
    assert_eq!(c, Matrix([[1, 2], [3, 4], [5, 6]]));
    println!("stacked rows: {:?}", c.0);
}
