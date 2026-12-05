// The programs that are legal for Go and outside the IR validity, for Harness.kt. Kotlin's
// legality rejects the two shifts; they are printed here through the printer without the check.
fun table(): Map<String, Pair<Int, (List<UInt>) -> UInt>> = mapOf(
    "shift_far" to Pair(1) { a -> shift_far(a[0]) },
    "rotl_far" to Pair(1) { a -> rotl_far(a[0]) },
    "shift_by_any" to Pair(2) { a -> shift_by_any(a[0], a[1]) },
)
