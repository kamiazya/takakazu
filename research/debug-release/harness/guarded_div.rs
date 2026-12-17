fn call(_name: &str, a: &[u32]) -> Vec<u32> {
    guarded_div_rem(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]).to_vec()
}
