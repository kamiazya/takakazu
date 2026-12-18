#[path = "../common/check.rs"]
mod check;
fn main() {
    let g = pipe::Gpu { uploads: Default::default(), dispatches: Default::default(), readbacks: Default::default(), fail: false };
    let bad = check::check("gpu plan with CPU MOCK device", &mut |xs, k| pipe::normalize(&g, xs, k).expect("mock"));
    let (u, d, r) = (g.uploads.get(), g.dispatches.get(), g.readbacks.get());
    let _ = pipe::normalize(&g, &[1, 2, 3], 7);
    println!("per call: uploads {}, dispatches {}, readbacks {}", g.uploads.get() - u, g.dispatches.get() - d, g.readbacks.get() - r);
    let f = pipe::Gpu { uploads: Default::default(), dispatches: Default::default(), readbacks: Default::default(), fail: true };
    println!("injected device error surfaces as: {:?}", pipe::normalize(&f, &[1], 7));
    println!("validation error before device: {:?}", pipe::normalize(&f, &[0xFFFF_FFFF], 7));
    std::process::exit(if bad == 0 { 0 } else { 1 });
}
