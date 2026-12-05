// The programs that are legal for Go and outside the IR validity, for harness.go.
package main

func table() (map[string]entry, map[string]func([]uint32) uint32) {
	fns := map[string]entry{
		"shift_far":    {1, func(a []uint32) uint32 { return shift_far(a[0]) }},
		"rotl_far":     {1, func(a []uint32) uint32 { return rotl_far(a[0]) }},
		"shift_by_any": {2, func(a []uint32) uint32 { return shift_by_any(a[0], a[1]) }},
	}
	return fns, map[string]func([]uint32) uint32{}
}
