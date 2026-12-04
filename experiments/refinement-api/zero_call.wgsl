
// Appended by check.sh to the emitted WESL: a call of the step with the constant 0, which
// violates the requirement stated in the comments. naga must accept the module.
fn zero_call() -> u32 {
    return xorshift32_step(0u);
}
