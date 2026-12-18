// Hand-written harness part shared by every fixture: compares a realisation of Pipe.normalize with the
// reference values computed by Lean's interpreter (vectors.rs). Sampled inputs only.
include!("../../out/neg/vectors.rs");

fn xs32(mut x: u32) -> u32 {
    x ^= x << 13;
    x ^= x >> 17;
    x ^ (x << 5)
}

pub fn big_input() -> Vec<u32> {
    let (len, seed, mask, _, _) = BIG;
    let mut s = seed;
    (0..len).map(|_| { s = xs32(s); if mask { s & 0xEFFF_FFFF } else { s } }).collect()
}

fn fnv(a: &[u32]) -> u32 {
    a.iter().fold(2166136261u32, |h, &x| (h ^ x).wrapping_mul(16777619))
}

/// Returns the number of mismatches (cases + the big input).
pub fn check(name: &str, f: &mut dyn FnMut(&[u32], u32) -> Result<Vec<u32>, u32>) -> usize {
    let mut bad = 0;
    for (i, (k, xs, want)) in CASES.iter().enumerate() {
        let got = f(xs, *k);
        let ok = match (&got, want) {
            (Ok(g), Ok(w)) => g.as_slice() == *w,
            (Err(g), Err(w)) => g == w,
            _ => false,
        };
        if !ok {
            if bad < 3 { println!("{name}: case {i} differs: got {got:?}, want {want:?}"); }
            bad += 1;
        }
    }
    let got = f(&big_input(), BIG.3).map(|v| fnv(&v));
    if got != BIG.4 { println!("{name}: big input differs: got {got:?}, want {:?}", BIG.4); bad += 1; }
    let errs = CASES.iter().filter(|c| c.2.is_err()).count();
    println!("{name}: {} cases ({} expected errors) + 1 big input (len {}): {} mismatches", CASES.len(), errs, BIG.0, bad);
    bad
}
