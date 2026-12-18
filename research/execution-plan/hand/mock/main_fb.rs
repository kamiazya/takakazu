#[path = "../common/check.rs"]
mod check;
fn main() {
    let ok = pipe::Gpu { uploads: Default::default(), dispatches: Default::default(), readbacks: Default::default(), fail: false };
    let bad = pipe::Gpu { uploads: Default::default(), dispatches: Default::default(), readbacks: Default::default(), fail: true };
    let mut total = 0;
    for (name, dev) in [("mock device", Some(&ok)), ("failing mock device", Some(&bad)), ("no device", None)] {
        let mut ran = std::collections::BTreeMap::new();
        total += check::check(name, &mut |xs, k| { let (r, how) = pipe::normalize(dev, xs, k); *ran.entry(format!("{how:?}")).or_insert(0) += 1; r });
        println!("  ran: {ran:?}");
    }
    std::process::exit(if total == 0 { 0 } else { 1 });
}
