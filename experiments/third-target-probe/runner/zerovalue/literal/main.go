// Negative control: another package cannot write the unexported field, so a composite literal
// with the value 0 is rejected by the compiler. Only the zero value gets past the constructor.
package main

import "zerovalue/refined"

func main() {
	_ = refined.NonZeroU32{v: 0}
}
