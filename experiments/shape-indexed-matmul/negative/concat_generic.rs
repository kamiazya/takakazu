// Probe: a result type whose number of rows is the sum of two const parameters. check.sh
// records what rustc reports for it.
pub fn vstack<const R1: usize, const R2: usize, const C: usize>(
    a: [[u32; C]; R1],
    b: [[u32; C]; R2],
) -> [[u32; C]; R1 + R2] {
    let _ = (a, b);
    loop {}
}

fn main() {}
