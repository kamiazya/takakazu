// Probe: flat storage whose length is computed from the const parameters. check.sh records
// what rustc reports for it.
pub struct Flat<const R: usize, const C: usize>(pub [u32; R * C]);

fn main() {}
