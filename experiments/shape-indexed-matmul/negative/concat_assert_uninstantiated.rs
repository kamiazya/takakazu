// Probe: a generic library function that stacks one row on two rows into a result of four
// rows, for every number of columns, and is never called. check.sh records what rustc reports
// for a full library build of it.
use matrix::{vstack, Matrix};

pub fn stack4<const C: usize>(a: &Matrix<1, C>, b: &Matrix<2, C>) -> Matrix<4, C> {
    vstack(a, b)
}
