// Probe: flat_generic.rs with the unstable feature that would allow the computed length.
// The where clause is the bound that the feature asks for, so that the feature attribute is
// the only thing left to reject. check.sh records what rustc reports for it on the stable
// channel.
#![feature(generic_const_exprs)]
pub struct Flat<const R: usize, const C: usize>(pub [u32; R * C])
where
    [(); R * C]:;

fn main() {}
