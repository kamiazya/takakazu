// Must NOT compile: xorshift32_next takes a NonZeroU32, so a plain u32, which may be 0, is
// rejected by the type checker. check.sh expects rustc to fail with E0308 at the marked call,
// and the same file with that argument replaced by the state that the checked constructor
// returns to compile.
use refinement_api::{xorshift32_next, xorshift32_state};

fn main() {
    let word: u32 = 5;
    if let Some(state) = xorshift32_state(word) {
        let _ = xorshift32_next(state);
        let _ = xorshift32_next(word); // rejected
    }
}
