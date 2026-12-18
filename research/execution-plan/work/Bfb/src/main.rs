#[path = "../../../hand/common/check.rs"]
mod check;
fn main() {
    let gpu = pipe::Gpu::new();
    match &gpu { Ok(g) => println!("adapter: {}", g.adapter_info), Err(e) => println!("no device: {e:?}") }
    let mut ran = std::collections::BTreeMap::new();
    let bad1 = check::check("fallback plan, device if any", &mut |xs, k| {
        let (r, how) = pipe::normalize(gpu.as_ref().ok(), xs, k);
        *ran.entry(format!("{how:?}")).or_insert(0) += 1;
        r
    });
    let mut ran0 = std::collections::BTreeMap::new();
    let bad2 = check::check("fallback plan, no device given", &mut |xs, k| {
        let (r, how) = pipe::normalize(None, xs, k);
        *ran0.entry(format!("{how:?}")).or_insert(0) += 1;
        r
    });
    println!("ran (device if any): {ran:?}");
    println!("ran (None): {ran0:?}");
    std::process::exit(if bad1 + bad2 == 0 { 0 } else { 1 });
}
