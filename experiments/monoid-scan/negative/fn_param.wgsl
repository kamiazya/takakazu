// Must not validate: a function that takes the operation as a parameter. WGSL has no function
// types and no function values.
fn xor_op(a: u32, b: u32) -> u32 {
    return a ^ b;
}

fn scan1(op: fn(u32, u32) -> u32, s: u32, x: u32) -> u32 {
    return op(s, x);
}
