fn call(_name: &str, a: &[u32]) -> Vec<u32> {
    let mut state = [0u32; 16];
    state.copy_from_slice(&a[3..19]);
    heat_advance(&mut state, a[0], a[1], a[2]);
    state.to_vec()
}
