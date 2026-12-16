// Handwritten Kotlin/JVM contrast for the third-target probe. Not generated.

@file:OptIn(ExperimentalUnsignedTypes::class)
// Usage: java -jar contrast.jar <go/testdata/vectors.txt> <dir with xorshift.bin, addwords.bin, divnz.bin>
// Expected values come from Lean (the same files as the Go test).

import java.io.File
import java.nio.ByteBuffer
import java.nio.ByteOrder

fun xorshift(x0: UInt): UInt {
    val a = x0 xor (x0 shl 13)
    val b = a xor (a shr 17)
    return b xor (b shl 5)
}

/** Model 2 with a declared failure, as Kotlin can express it: null on overflow. */
fun checkedAdd(a: UInt, b: UInt): UInt? {
    val s = a + b
    return if (s < a) null else s
}

@JvmInline
value class NonZero private constructor(val v: UInt) {
    init {
        require(v != 0u) { "zero divisor" }
    }

    companion object {
        fun of(v: UInt): NonZero? = if (v == 0u) null else NonZero(v)
    }
}

fun divNZ(a: UInt, d: NonZero): UInt = a / d.v

var failures = 0

fun row(name: String, ok: Boolean, detail: String) {
    println("${if (ok) "PASS" else "FAIL"} $name: $detail")
    if (!ok) failures++
}

fun hex(s: String): UInt = s.toLong(16).toUInt()

fun words(file: File, width: Int): List<UIntArray> {
    val buf = ByteBuffer.wrap(file.readBytes()).order(ByteOrder.LITTLE_ENDIAN)
    val out = ArrayList<UIntArray>()
    while (buf.remaining() >= 4 * width) out.add(UIntArray(width) { buf.getInt().toUInt() })
    return out
}

fun main(args: Array<String>) {
    val vectors = File(args[0]).readLines().filter { it.isNotBlank() && !it.startsWith("#") }
        .map { line ->
            val (lhs, rhs) = line.split(" -> ")
            val fs = lhs.split(" ")
            Triple(fs[0], fs.drop(1), rhs)
        }
    val dir = File(args[1])

    // Model 1
    var n = 0
    var bad = 0
    for ((m, ins, out) in vectors) if (m == "xorshift") {
        n++; if (xorshift(hex(ins[0])) != hex(out)) bad++
    }
    for (r in words(File(dir, "xorshift.bin"), 2)) {
        n++; if (xorshift(r[0]) != r[1]) bad++
    }
    row("kotlin model1 xorshift (UInt)", bad == 0, "$n records, $bad mismatches")

    // Model 2: overflow (null) exactly where the IR's ok word is 0, value otherwise.
    n = 0; bad = 0
    for (r in words(File(dir, "addwords.bin"), 4)) {
        n++
        val got = checkedAdd(r[0], r[1])
        if ((got == null) != (r[3] == 0u) || (got != null && got != r[2])) bad++
    }
    row("kotlin model2 checkedAdd (UInt?)", bad == 0, "$n records, $bad mismatches")

    // Model 3: the value class refuses 0 at construction.
    n = 0; bad = 0
    for (r in words(File(dir, "divnz.bin"), 3)) {
        n++
        val d = NonZero.of(r[1])
        if (d == null || divNZ(r[0], d) != r[2]) bad++
    }
    row("kotlin model3 divNZ (value class)", bad == 0 && NonZero.of(0u) == null,
        "$n records, $bad mismatches; NonZero.of(0u) == null")

    // Model 3, JVM-level bypass: the boxing constructor of the value class, by reflection.
    val bypass = try {
        val ctor = NonZero::class.java.getDeclaredConstructor(Int::class.javaPrimitiveType)
        ctor.isAccessible = true
        val boxed = ctor.newInstance(0) as NonZero
        try {
            "made NonZero(v=${boxed.v}); divNZ -> ${divNZ(7u, boxed)}"
        } catch (e: ArithmeticException) {
            "made NonZero(v=${boxed.v}); divNZ -> ArithmeticException"
        }
    } catch (e: Throwable) {
        "refused: ${e::class.java.simpleName}: ${e.message ?: e.cause?.message}"
    }
    println("OBSERVATION jvm reflection bypass of NonZero: $bypass")

    // Control 3: shift count >= 32. Kotlin/JVM masks the count (40 and 31 = 8).
    val x = 0xDEADBEEFu
    val k = 40
    row("control3 kotlin UInt shl 40 masks to shl 8", (x shl k) == (x shl 8) && (x shl k) != 0u,
        "x shl 40 = ${(x shl k).toString(16)}, IR/Go value is 0")
    val xi = 0xDEADBEEF.toInt()
    row("control3 jvm int << 40 masks to << 8", (xi shl k) == (xi shl 8), "int: ${Integer.toHexString(xi shl k)}")

    // Control 4: MIN / -1 on the signed carrier. The IR value of 0x80000000 / 0xFFFFFFFF.
    val want = vectors.first { it.first == "divnz_checked" && it.second == listOf("80000000", "ffffffff") }.third
    val signed = (Int.MIN_VALUE / -1).toUInt()
    val unsigned = 0x80000000u / 0xFFFFFFFFu
    row("control4 signed Int.MIN_VALUE / -1 differs from the IR (caught)", signed != hex(want),
        "signed carrier gives ${signed.toString(16)}, no exception; IR gives $want")
    row("control4 UInt division agrees with the IR", unsigned == hex(want),
        "UInt gives ${unsigned.toString(16)} (Integer.divideUnsigned)")

    // Control 5: divide by zero without the refinement.
    val zero = 0u
    val c5 = try { "${7u / zero}" } catch (e: ArithmeticException) { "ArithmeticException" }
    row("control5 kotlin UInt 7u / 0u throws", c5 == "ArithmeticException", c5)

    // H3 contrast: Float a*b + c on the JVM (no contraction since Java 17, JEP 306).
    val (_, ins, out) = vectors.first { it.first == "muladd_tworound" }
    val a = Float.fromBits(hex(ins[0]).toInt())
    val b = Float.fromBits(hex(ins[1]).toInt())
    val c = Float.fromBits(hex(ins[2]).toInt())
    var plain = 0u
    for (i in 0 until 200_000) plain = (a * b + c).toRawBits().toUInt() // warm the JIT
    row("H3 contrast kotlin Float a*b+c on the constructed input", plain == hex(out),
        "got ${plain.toString(16)}, two roundings $out; Math.fma gives " +
            Math.fma(a, b, c).toRawBits().toUInt().toString(16))

    println("kotlin/jvm rows failed: $failures")
    if (failures != 0) kotlin.system.exitProcess(1)
}
