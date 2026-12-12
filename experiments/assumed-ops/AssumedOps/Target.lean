import Evidentc.Assumed.Target

/-!
# The target semantics with assumed calls

The Rust and WGSL functions with calls of assumed operations, their relational semantics and
printers, whose faithfulness to rustc and WGSL implementations the claim
`target_semantics_faithful` assumes, were written here and moved to the evidentc library: they
are `Evidentc.Assumed.Target` (namespaces `Evidentc.Assumed.Rust` and `Evidentc.Assumed.Wgsl`),
unchanged. This module, which the claim names, imports them.

This module depends on Lean core, evident-std and evidentc only.
-/
