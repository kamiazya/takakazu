// Package refined holds a uint32 refined to non-zero values, with the only checked constructor
// Go offers: a function that refuses 0. Its field is unexported, so no other package can
// write it.
package refined

// NonZeroU32 is meant to hold a non-zero uint32.
type NonZeroU32 struct{ v uint32 }

// New returns the refined value of x, and false for 0.
func New(x uint32) (NonZeroU32, bool) {
	if x == 0 {
		return NonZeroU32{}, false
	}
	return NonZeroU32{x}, true
}

// Get returns the value.
func (n NonZeroU32) Get() uint32 { return n.v }

// Div divides by the refined value, trusting the refinement.
func Div(x uint32, d NonZeroU32) uint32 { return x / d.v }
