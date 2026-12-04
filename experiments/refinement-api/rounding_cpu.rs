// Hand-written control: the pinned values of the Lean theorems on rounding
// (RefinementApi.Rounding and the theorems of experiments/refined-values and
// experiments/conversions that it cites), computed by compiled Rust. It prints the lines of
// `lake exe generate rounding`; check.sh compares the two texts.
//
// `Positive` is a refined type written by hand: a private field, a checked constructor, and a
// product that returns a `Positive` only after the check, because the product of two positive
// values can round to zero (RefinementApi.mul_not_preserving).
use std::hint::black_box;

mod positive {
    #[derive(Clone, Copy)]
    pub struct Positive(f32);

    impl Positive {
        /// Boundary validation: `x > 0.0` is false for a zero, a negative value and a NaN.
        pub fn new(x: f32) -> Option<Positive> {
            if x > 0.0 {
                Some(Positive(x))
            } else {
                None
            }
        }

        pub fn get(self) -> f32 {
            self.0
        }

        /// The rounded product, checked again: it is not positive for every pair.
        pub fn mul_checked(self, other: Positive) -> Option<Positive> {
            Positive::new(self.0 * other.0)
        }
    }
}
use positive::Positive;

fn bits(x: f32) -> String {
    format!("{:08x}", x.to_bits())
}

fn mul_checked(a: u32, b: u32) -> String {
    let (Some(x), Some(y)) = (Positive::new(f32::from_bits(a)), Positive::new(f32::from_bits(b)))
    else {
        return "operand rejected".to_string();
    };
    match x.mul_checked(y) {
        Some(p) => bits(p.get()),
        None => "none".to_string(),
    }
}

fn main() {
    // black_box keeps the operations at run time; the values are the same either way.
    let b = |x: u32| black_box(x);
    // 2^-150 (1/2 unit of 2^-149) and 1.5 * 2^-150 (3/4 unit) as f64, converted to f32.
    println!("round 1/2 unit = {}", bits(black_box(f64::from_bits(0x3690_0000_0000_0000)) as f32));
    println!("round 3/4 unit = {}", bits(black_box(f64::from_bits(0x3698_0000_0000_0000)) as f32));
    for (x, y) in [(0x0d80_0000u32, 0x0d80_0000u32), (0x3f80_0000, 0x3f80_0000)] {
        println!("mul {x:08x} {y:08x} = {}", bits(f32::from_bits(b(x)) * f32::from_bits(b(y))));
    }
    for (x, y) in [(0x0d80_0000u32, 0x0d80_0000u32), (0x3f80_0000, 0x3f80_0000)] {
        println!("mul_checked {x:08x} {y:08x} = {}", mul_checked(b(x), b(y)));
    }
    println!("sub_of_u32 16777217 16777216 = {}", bits(b(16777217u32) as f32 - b(16777216u32) as f32));
    println!("of_u32 16777217 = {}", bits(b(16777217u32) as f32));
    println!("as_u32 3f000000 = {}", f32::from_bits(b(0x3f00_0000)) as u32);
}
