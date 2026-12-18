// Case C reference implementation (the "existing implementation"): the cubic in Horner form, f64.
// Prints one line per sample input: input bits and output bits, in hex.
fn poly_ref(x: f64) -> f64 {
    ((0.125 * x + 2.0) * x + -2.5) * x + 0.75
}

fn main() {
    for k in 0..48u32 {
        let x = -6.0 + (k as f64) * 0.27;
        println!("{:016x} {:016x}", x.to_bits(), poly_ref(x).to_bits());
    }
}
