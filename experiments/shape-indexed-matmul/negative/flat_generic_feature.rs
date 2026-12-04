// Probe: flat_generic.rs with the unstable feature that would allow the computed length.
// check.sh records what rustc reports for it on the stable channel.
#![feature(generic_const_exprs)]
pub struct Flat<const R: usize, const C: usize>(pub [u32; R * C]);

fn main() {}
