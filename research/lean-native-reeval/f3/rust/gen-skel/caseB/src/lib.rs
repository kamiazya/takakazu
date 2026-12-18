// Hand-written harness (F3 case B). `mix_cpu.rs` is generated.
mod mix_cpu;
pub use mix_cpu::mix;

#[cfg(test)]
mod tests {
    #[test]
    fn mix_values() {
        for (x, y) in [(0u32, 0u32), (1, 2), (u32::MAX, u32::MAX), (0x1234_5678, 0x9abc_def0)] {
            assert_eq!(super::mix(x, y), (x ^ (y << 3)).wrapping_add(y));
        }
    }
}
