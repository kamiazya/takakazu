// A TRANSLITERATION, not the generated file: heat_advance of experiments/scalar-params, written
// from its IR program (ScalarParams/U32Heat.lean, `program`) in the forms the Rust printers use
// (Evidentc/Target/Rust.lean: `a.wrapping_add(b)`, `a.wrapping_mul(b)`, `a >> (k & 31u32)`;
// Evidentc/Target/RustIndexed.lean: `state[e as usize]`, `for i in 0..Nu32`). The experiment's
// README prints only the signature; the emitted text needs a Lean build.

pub fn heat_advance(state: &mut [u32; 16], p: u32, q: u32, s: u32) {
    let first = state[0u32 as usize];
    let mut prev = first;
    for i in 0..14u32 {
        let c = state[i.wrapping_add(1u32) as usize];
        let r = state[i.wrapping_add(2u32) as usize];
        state[i.wrapping_add(1u32) as usize] = prev.wrapping_mul(p).wrapping_add(c.wrapping_mul(q)).wrapping_add(r.wrapping_mul(p)) >> (s & 31u32);
        prev = c;
    }
}
