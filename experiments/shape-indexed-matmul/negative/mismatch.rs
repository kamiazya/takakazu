// Must NOT compile: the left matrix has 3 columns and the right one 2 rows. check.sh records
// the error code that rustc reports and requires E0308.
use matrix::Matrix;

fn main() {
    let a = Matrix::<2, 3>([[1, 2, 3], [4, 5, 6]]);
    let b = Matrix::<2, 2>([[7, 8], [9, 10]]);
    let c = a.mul(&b);
    println!("{:?}", c.0);
}
