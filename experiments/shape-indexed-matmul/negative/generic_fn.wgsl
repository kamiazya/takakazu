// Probe: a function with template parameters for the shape. check.sh records what naga reports.
fn matmul<R, C>(a: array<u32, R>) -> u32 {
    return a[0];
}
