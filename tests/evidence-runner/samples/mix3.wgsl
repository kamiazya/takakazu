fn mix3(a: u32, b: u32, c: u32) -> u32 {
    return ((a ^ (b >> 7u)) * 2654435769u) - c;
}