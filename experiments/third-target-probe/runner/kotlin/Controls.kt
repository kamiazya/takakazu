// Negative controls on Kotlin/JVM, written by hand: an unsigned division by zero throws, a
// value class whose init block refuses 0 cannot be constructed with 0, and an overflowing
// unsigned constant expression compiles and wraps (unlike Go, which rejects it).
@JvmInline
value class NonZeroU32(val v: UInt) {
    init {
        require(v != 0u) { "zero" }
    }
}

fun quotient(x: UInt, d: UInt): UInt = x / d

fun main() {
    try {
        println("quotient: " + quotient(7u, 0u))
    } catch (e: ArithmeticException) {
        println("division by zero: ArithmeticException")
    }
    try {
        println("refined: " + NonZeroU32(0u).v)
    } catch (e: IllegalArgumentException) {
        println("refined zero: IllegalArgumentException")
    }
    println("constant overflow: " + (4294967295u + 1u))
}
