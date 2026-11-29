// Evaluates the generated function at 11 visible wavelengths (415–685 nm) and at edge inputs.
#[path = "out/rayleigh.rs"]
mod rayleigh;

fn main() {
    for nm in [415, 445, 475, 505, 535, 550, 565, 595, 625, 655, 685] {
        println!("{nm},{:.16e}", rayleigh::rayleigh(nm as f32));
    }
    let edges: [(&str, f32); 6] = [
        ("min_subnormal", f32::from_bits(1)),
        ("min_positive_normal", f32::MIN_POSITIVE),
        ("1e-6", 1e-6),
        ("1e-3", 1e-3),
        ("1e30", 1e30),
        ("max", f32::MAX),
    ];
    for (name, x) in edges {
        let y = rayleigh::rayleigh(x);
        println!("edge,{name},{x:e},{y:e},finite={}", y.is_finite());
    }
}
