// The Kotlin vector runner of the third-target-probe experiment, written by hand. It is
// compiled with the Kotlin file that the Lean report emits and with one table (TableModels.kt
// or TableDifference.kt), and reads the same vectors as the Go runner: one line per input, the
// function name, the arguments and the expected value, in decimal. It prints the number of
// inputs and of mismatches per function and in total, and exits with code 1 on a malformed line,
// or on a mismatch unless its second argument is --count-mismatches.
import java.io.File
import kotlin.system.exitProcess

fun main(args: Array<String>) {
    if (args.isEmpty() || args.size > 2 || (args.size == 2 && args[1] != "--count-mismatches")) {
        System.err.println("usage: Harness VECTORS [--count-mismatches]")
        exitProcess(2)
    }
    val fns = table()
    val inputs = sortedMapOf<String, Int>()
    val mismatches = sortedMapOf<String, Int>()
    var total = 0
    var bad = 0
    for (line in File(args[0]).readLines()) {
        val f = line.trim().split(Regex("\\s+")).filter { it.isNotEmpty() }
        if (f.isEmpty()) continue
        val e = fns[f[0]]
        if (e == null || f.size != e.first + 2) {
            System.err.println("malformed line: $line")
            exitProcess(1)
        }
        val vals = f.drop(1).map { it.toUInt() }
        val got = e.second(vals.take(e.first))
        inputs[f[0]] = (inputs[f[0]] ?: 0) + 1
        mismatches[f[0]] = mismatches[f[0]] ?: 0
        total++
        if (got != vals[e.first]) {
            mismatches[f[0]] = mismatches[f[0]]!! + 1
            bad++
        }
    }
    for ((n, c) in inputs) println("function $n inputs $c mismatches ${mismatches[n]}")
    println("total inputs $total mismatches $bad")
    if (total == 0 || (bad != 0 && args.size == 1)) exitProcess(1)
}
