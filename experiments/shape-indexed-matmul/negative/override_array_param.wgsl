// Probe: a function that takes an array whose length is an override declaration, fixed when a
// pipeline is created. check.sh records what naga reports, and what it reports for its own
// WGSL output of this module.
override N: u32 = 4u;

fn first(a: array<u32, N>) -> u32 {
    return a[0];
}
