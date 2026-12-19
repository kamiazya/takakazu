// Hand-written harness (F3 case A). The two modules are generated (out/gen/<run>/caseA/src/).
mod sum4_30;
mod sum4_62;
pub use sum4_30::sum4_30;
pub use sum4_62::sum4_62;

#[cfg(test)]
mod tests {
    use super::*;
    fn w(x: i32) -> u32 { x as u32 }
    fn split(x: i64) -> (u32, u32) { ((x >> 32) as u32, x as u32) }
    #[test]
    fn one_word_on_30_bit_inputs() {
        let m = (1i32 << 29) - 1;
        for v in [(m, m, m, m), (-m - 1, -m - 1, -m - 1, -m - 1), (m, -m, 7, -3), (0, 0, 0, 0)] {
            let got = sum4_30(w(v.0), w(v.1), w(v.2), w(v.3)) as i32;
            assert_eq!(got as i64, v.0 as i64 + v.1 as i64 + v.2 as i64 + v.3 as i64);
        }
    }
    #[test]
    fn two_words_on_62_bit_inputs() {
        let m = (1i64 << 61) - 1;
        for v in [(m, m, m, m), (-m - 1, -m - 1, -m - 1, -m - 1), (m, -m, 7, -3)] {
            let (a, b, c, d) = (split(v.0), split(v.1), split(v.2), split(v.3));
            let r = sum4_62(a.0, a.1, b.0, b.1, c.0, c.1, d.0, d.1);
            let got = ((r[0] as u64) << 32 | r[1] as u64) as i64;
            assert_eq!(got as i128, v.0 as i128 + v.1 as i128 + v.2 as i128 + v.3 as i128);
        }
    }
    /// Outside the selected range the generated code does not refuse: it wraps.
    #[test]
    fn no_refusal_at_run_time() {
        assert_eq!(sum4_30(w(i32::MAX), 1, 0, 0) as i32, i32::MIN);
    }
}
