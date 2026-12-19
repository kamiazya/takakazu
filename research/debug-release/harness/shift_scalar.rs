fn call(_name: &str, a: &[u32]) -> Vec<u32> {
    vec![shr_masked(a[0], a[1])]
}
