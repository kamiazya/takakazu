#[path = "../../../hand/common/check.rs"]
mod check;
use std::sync::atomic::Ordering::SeqCst;
fn main() {
    let gpu = match pipe::Gpu::new() {
        Ok(g) => g,
        Err(e) => { println!("GPU NOT EXECUTED: {e:?}"); std::process::exit(2) }
    };
    println!("adapter: {}", gpu.adapter_info);
    println!("max_len: {}", gpu.max_len());
    let mut gpu_errors = 0;
    let bad = check::check("gpu plan", &mut |xs, k| match pipe::normalize(&gpu, xs, k) {
        Ok(r) => r,
        Err(e) => { gpu_errors += 1; println!("gpu error: {e:?}"); Err(u32::MAX) }
    });
    // one non-empty valid call, to count transfers per call
    let (u, d, r) = (gpu.uploads.load(SeqCst), gpu.dispatches.load(SeqCst), gpu.readbacks.load(SeqCst));
    let _ = pipe::normalize(&gpu, &[1, 2, 3], 7);
    println!("per call: uploads {}, dispatches {}, readbacks {}",
        gpu.uploads.load(SeqCst) - u, gpu.dispatches.load(SeqCst) - d, gpu.readbacks.load(SeqCst) - r);
    println!("totals: uploads {u}, dispatches {d}, readbacks {r}, gpu errors {gpu_errors}");
    std::process::exit(if bad == 0 { 0 } else { 1 });
}
