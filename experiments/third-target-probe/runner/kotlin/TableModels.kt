// The functions of the models for Harness.kt.
fun table(): Map<String, Pair<Int, (List<UInt>) -> UInt>> = mapOf(
    "xoshiro128pp_output" to Pair(2) { a -> xoshiro128pp_output(a[0], a[1]) },
    "xoshiro128ss_output" to Pair(1) { a -> xoshiro128ss_output(a[0]) },
    "tile_pattern_word" to Pair(8) { a -> tile_pattern_word(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]) },
)
