//! Compares `pipe_cpu::normalize` with reference values from Lean's interpreter (`lean/scripts/Vectors.lean`).
//! Sampled inputs only (7 boundary + 300 xorshift cases + one 70000-element input); not a proof.
include!("data/vectors.rs");

fn xs32(mut x: u32) -> u32 {
    x ^= x << 13;
    x ^= x >> 17;
    x ^ (x << 5)
}

fn big_input() -> Vec<u32> {
    let (len, seed, mask, _, _) = BIG;
    let mut s = seed;
    (0..len)
        .map(|_| {
            s = xs32(s);
            if mask { s & 0xEFFF_FFFF } else { s }
        })
        .collect()
}

fn fnv(a: &[u32]) -> u32 {
    a.iter().fold(2166136261u32, |h, &x| (h ^ x).wrapping_mul(16777619))
}

fn mismatches(cases: &[(u32, &[u32], Result<&[u32], u32>)]) -> usize {
    let mut bad = 0;
    for (k, xs, want) in cases {
        let ok = match (cpu_only::run(xs, *k), want) {
            (Ok(g), Ok(w)) => g.as_slice() == *w,
            (Err(g), Err(w)) => g == *w,
            _ => false,
        };
        bad += usize::from(!ok);
    }
    bad
}

#[test]
fn cpu_realisation_matches_lean() {
    let errs = CASES.iter().filter(|c| c.2.is_err()).count();
    assert_eq!(mismatches(CASES), 0);
    let (_, _, _, k, want) = BIG;
    let got = cpu_only::run(&big_input(), k).map(|v| fnv(&v));
    assert_eq!(got, want);
    println!("cases {} (expected errors {}), big input 1, mismatches 0", CASES.len(), errs);
}

/// Negative control: one mutated reference value must give exactly one mismatch.
#[test]
fn mutated_reference_is_detected() {
    let mut cases: Vec<(u32, &[u32], Result<&[u32], u32>)> = CASES.to_vec();
    let i = cases.iter().position(|c| matches!(c.2, Ok(w) if !w.is_empty())).unwrap();
    let w = cases[i].2.unwrap();
    let mutated: Vec<u32> = w.iter().enumerate().map(|(j, &x)| if j == 0 { x ^ 1 } else { x }).collect();
    let leaked: &'static [u32] = Box::leak(mutated.into_boxed_slice());
    cases[i].2 = Ok(leaked);
    assert_eq!(mismatches(&cases), 1);
}
