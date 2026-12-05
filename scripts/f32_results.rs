// The equality on f32 results with which the tests compare a generated Rust or WGSL function
// with a model, a reference or another function, and the counts that such a comparison reports.
// A program includes this file as a module:
//
//     #[path = "../../scripts/f32_results.rs"]
//     mod f32_results;
//
// Why an equality other than plain bit equality: the semantics of the Rust and WGSL ASTs (see
// Evidentc/Target/Binary32.lean, section "NaN results") holds for every `Binary32Ops`, whose
// operations are functions of their operands, and the model `Binary32.rne` returns the one quiet
// NaN 0x7FC00000. A NaN result of rustc's or a WGSL implementation's f32 arithmetic is any NaN:
// neither fixes its sign or payload, and the bits can depend on code generation (LLVM may
// exchange the operands of a commutative operation, and x86 returns the payload of its first
// NaN operand), not only on the operands. So two results agree when
//
// * neither is a NaN and they have the same bits (the sign of zero included), or
// * both are NaNs, whatever their bits.
//
// `same` is that equality. It identifies all NaNs and nothing else: a NaN against a value that
// is not a NaN, in either order, differs. Where a test observes that no NaN result differed in
// its bits (`Agreement::nan_bits_differ` is 0), it has shown plain bit equality on its inputs
// too, and its claim may say so.
#![allow(dead_code)]

/// The bit pattern is a NaN: the exponent field all ones and a nonzero trailing significand.
pub fn is_nan(w: u32) -> bool {
    w & 0x7fff_ffff > 0x7f80_0000
}

/// The two results agree: equal bits when neither is a NaN, and both NaNs otherwise.
pub fn same(a: u32, b: u32) -> bool {
    if is_nan(a) || is_nan(b) {
        is_nan(a) && is_nan(b)
    } else {
        a == b
    }
}

/// `same` on `f32` values.
pub fn same_f32(a: f32, b: f32) -> bool {
    same(a.to_bits(), b.to_bits())
}

/// The counts of a comparison of results under `same`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Agreement {
    /// Results compared.
    pub compared: u64,
    /// Pairs in which both results are NaNs.
    pub nan: u64,
    /// Of those, the pairs whose bits differ.
    pub nan_bits_differ: u64,
    /// Pairs that differ under `same`: different bits where one is not a NaN.
    pub mismatched: u64,
}

impl Agreement {
    /// Compares `got` with `want`, counts the pair and returns whether they agree.
    pub fn compare(&mut self, got: u32, want: u32) -> bool {
        self.compared += 1;
        if is_nan(got) && is_nan(want) {
            self.nan += 1;
            self.nan_bits_differ += u64::from(got != want);
        }
        let ok = same(got, want);
        self.mismatched += u64::from(!ok);
        ok
    }

    /// `compare` on `f32` values.
    pub fn compare_f32(&mut self, got: f32, want: f32) -> bool {
        self.compare(got.to_bits(), want.to_bits())
    }

    /// The counts as one line, for logs that the checks read:
    /// "LABEL: C results compared, N both NaN (D of them with different bits), M mismatched".
    pub fn line(&self, label: &str) -> String {
        format!(
            "{label}: {} results compared, {} both NaN ({} of them with different bits), {} mismatched",
            self.compared, self.nan, self.nan_bits_differ, self.mismatched
        )
    }
}

/// Checks `same` on boundary patterns, so that a program that includes this file can refuse to
/// compare anything with a broken equality. Returns the first case that fails.
pub fn self_test() -> Result<(), String> {
    // (a, b, whether they agree)
    let cases: [(u32, u32, bool); 12] = [
        (0x7fc0_0000, 0x7fc0_0000, true),  // the same NaN
        (0x7fc0_0000, 0xffc0_0001, true),  // NaNs of different sign and payload
        (0x7f80_0001, 0x7fc0_0000, true),  // a signalling and a quiet NaN
        (0x7fc0_0000, 0x7f80_0000, false), // a NaN and +inf
        (0x7f80_0000, 0x7fc0_0000, false), // the same, the other way round
        (0x7fc0_0000, 0x0000_0000, false), // a NaN and +0
        (0x3f80_0000, 0xffc0_0000, false), // 1 and a NaN
        (0x0000_0000, 0x8000_0000, false), // +0 and -0
        (0x7f80_0000, 0x7f80_0000, true),  // +inf
        (0x0000_0001, 0x0000_0001, true),  // the smallest subnormal
        (0x3f80_0000, 0x3f80_0001, false), // 1 and its successor
        (0x7f7f_ffff, 0x7f80_0000, false), // the largest finite value and +inf
    ];
    for (a, b, want) in cases {
        if same(a, b) != want {
            return Err(format!("same({a:#010x}, {b:#010x}) is {}, expected {want}", !want));
        }
    }
    let mut t = Agreement::default();
    for (a, b, _) in cases {
        t.compare(a, b);
    }
    let want = Agreement { compared: 12, nan: 3, nan_bits_differ: 2, mismatched: 7 };
    if t != want {
        return Err(format!("the counts are {t:?}, expected {want:?}"));
    }
    Ok(())
}
