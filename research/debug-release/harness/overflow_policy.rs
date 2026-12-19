fn call(name: &str, a: &[u32]) -> Vec<u32> {
    match name {
        "u32_checked_add" => u32_checked_add(a[0], a[1]).to_vec(),
        "i32_saturating_add" => vec![i32_saturating_add(a[0], a[1])],
        _ => panic!("harness: unknown function"),
    }
}
