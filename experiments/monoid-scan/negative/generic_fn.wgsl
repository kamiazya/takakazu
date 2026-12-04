// Must not validate: a function with a type parameter. WGSL has no user-defined generic
// functions; the type-generator syntax `name<...>` exists only for predeclared types and
// built-in functions.
fn scan1<T>(s: T, x: T) -> T {
    return s ^ x;
}
