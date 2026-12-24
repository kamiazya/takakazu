// Inputs for the example functions, written as little-endian words: every combination of the words LO, LO + 1, the middle, HI - 1
// and HI of each interval, then COUNT random rows; the distinct ones, sorted.
// The arguments are COUNT, then LO HI for each argument of the function.
use std::io::Write;

fn main() {
    let given: Vec<u64> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let range: Vec<[u64; 2]> = given[1..].chunks_exact(2).map(|c| [c[0], c[1]]).collect();
    let mut rows: Vec<Vec<u64>> = vec![vec![]];
    for [lo, hi] in &range {
        let ends = [*lo, lo + 1, (lo + hi) / 2, hi - 1, *hi];
        rows = rows.iter().flat_map(|r| ends.map(|w| [&r[..], &[w]].concat())).collect();
    }
    let mut state = 20261223u64;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        state >> 32
    };
    rows.extend((0..given[0]).map(|_| range.iter().map(|[lo, hi]| lo + next() % (hi - lo + 1)).collect()));
    rows.sort_unstable();
    rows.dedup();
    let bytes: Vec<u8> = rows.iter().flatten().flat_map(|w| (*w as u32).to_le_bytes()).collect();
    std::io::stdout().write_all(&bytes).unwrap();
}
