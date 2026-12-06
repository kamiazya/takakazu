// Checks a realization of exp on the CPU against the stated Rust bound (1 ULP of e^x, claim
// rust_exp_within_bound) on the bit patterns of the domain |x| <= 87.
//
// Usage: sweep_cpu STRIDE REALIZATION [UNDECIDED_FILE]
//        sweep_cpu reference FILE
//
// STRIDE 1 runs every bit pattern of the domain (2237399042: the magnitudes 0 to 0x42ae0000 with
// both signs); STRIDE n every n-th magnitude, with both signs. REALIZATION is `native` (the
// emitted exp_native, which is Rust's f32::exp), or a negative control that violates the bound:
// `m1` (exp_native(x) * 1.0000004, the f32 value 1 + 3·2^-23) or `m2` (exp_native of the next
// f32 above |x|, with the sign of x). Prints the C library's version, the values at a few inputs
// outside the domain (information, no claim), and one line of exp_check::Tally::line. Inputs
// whose classification the margin of the f64 reference cannot decide are written to
// UNDECIDED_FILE (lines "x z", decimal bit patterns) for check_reference.py.
//
// `reference FILE` writes, for every 65536-th magnitude of the domain with both signs, the line
// "x r" with r the bits of (x as f64).exp(), the reference, for check_reference.py.
//
// Exit code 0 if no input is outside the bound, 1 if one is, 2 on a usage error.
#[path = "exp_check.rs"]
mod exp_check;

use exp_check::{in_domain, strided, Bound, Tally, RUST};
use std::ffi::CStr;
use std::io::Write;
use std::os::raw::c_char;
use std::process::exit;

extern "C" {
    fn gnu_get_libc_version() -> *const c_char;
}

fn usage() -> ! {
    eprintln!("usage: sweep_cpu STRIDE (native | m1 | m2) [UNDECIDED_FILE] | sweep_cpu reference FILE");
    exit(2);
}

fn realize(name: &str, x: f32) -> f32 {
    match name {
        "native" => assumed_ops::exp_native(x),
        "m1" => assumed_ops::exp_native(x) * 1.0000004,
        _ => {
            let up = f32::from_bits((x.to_bits() & 0x7fff_ffff) + 1);
            assumed_ops::exp_native(if x.is_sign_negative() { -up } else { up })
        }
    }
}

fn sweep(stride: u32, name: &'static str, bound: Bound) -> Tally {
    let n = 0x42ae_0000u32 / stride + 1;
    let threads = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(1).min(8) as u32;
    let per = n.div_ceil(threads);
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut tally = Tally::default();
                    let lo = t * per;
                    let hi = (lo + per).min(n);
                    for i in lo..hi {
                        for x in [i * stride, (i * stride) | 0x8000_0000] {
                            let z = realize(name, f32::from_bits(x)).to_bits();
                            tally.add(x, z, bound);
                        }
                    }
                    tally
                })
            })
            .collect();
        let mut total = Tally::default();
        for h in handles {
            total.merge(&h.join().unwrap());
        }
        total
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "reference" {
        let mut f = std::fs::File::create(&args[2]).unwrap_or_else(|e| {
            eprintln!("{}: {e}", args[2]);
            exit(2)
        });
        let mut n = 0u64;
        for x in strided(65536) {
            debug_assert!(in_domain(x));
            let r = (f32::from_bits(x) as f64).exp();
            writeln!(f, "{x} {}", r.to_bits()).unwrap();
            n += 1;
        }
        println!("reference: {n} inputs");
        return;
    }
    if args.len() != 3 && args.len() != 4 {
        usage();
    }
    let stride: u32 = args[1].parse().unwrap_or_else(|_| usage());
    if stride == 0 {
        usage();
    }
    let name: &'static str = match args[2].as_str() {
        "native" => "native",
        "m1" => "m1",
        "m2" => "m2",
        _ => usage(),
    };
    let libc = unsafe { CStr::from_ptr(gnu_get_libc_version()) }.to_string_lossy().into_owned();
    println!("libc: glibc {libc}");
    for x in [0x0000_0000u32, 0x8000_0000, 0x42b1_7218, 0x42b2_0000, 0xc2cf_0000, 0x7f80_0000, 0xff80_0000, 0x7fc0_0000] {
        println!("outside or special: exp({x:08x}) = {:08x}", realize(name, f32::from_bits(x)).to_bits());
    }
    let tally = sweep(stride, name, RUST);
    println!("{}", tally.line(&format!("{name} stride {stride}")));
    for (x, z) in &tally.first_violations {
        println!("  outside: x {x:08x}, z {z:08x}, reference {:e}", (f32::from_bits(*x) as f64).exp());
    }
    if let Some(path) = args.get(3) {
        let mut f = std::fs::File::create(path).unwrap();
        for (x, z) in &tally.undecided_inputs {
            writeln!(f, "{x} {z}").unwrap();
        }
    }
    exit(if tally.violations == 0 { 0 } else { 1 });
}
