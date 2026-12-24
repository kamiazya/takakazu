fn xorshift32_step(state: u32) -> u32 {
    let a = state ^ (state << 13u);
    let b = a ^ (a >> 17u);
    return b ^ (b << 5u);
}