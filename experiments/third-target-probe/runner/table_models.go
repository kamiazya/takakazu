// The functions of the models for harness.go, and hand-written references of the xoshiro128
// output functions, written from the authors' C code: rotl(s0 + s3, 7) + s0 and
// rotl(s1 * 5, 7) * 9.
package main

import "math/bits"

func table() (map[string]entry, map[string]func([]uint32) uint32) {
	fns := map[string]entry{
		"xoshiro128pp_output": {2, func(a []uint32) uint32 { return xoshiro128pp_output(a[0], a[1]) }},
		"xoshiro128ss_output": {1, func(a []uint32) uint32 { return xoshiro128ss_output(a[0]) }},
		"tile_pattern_word": {8, func(a []uint32) uint32 {
			return tile_pattern_word(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7])
		}},
	}
	refs := map[string]func([]uint32) uint32{
		"xoshiro128pp_output": func(a []uint32) uint32 { return bits.RotateLeft32(a[0]+a[1], 7) + a[0] },
		"xoshiro128ss_output": func(a []uint32) uint32 { return bits.RotateLeft32(a[0]*5, 7) * 9 },
	}
	return fns, refs
}
