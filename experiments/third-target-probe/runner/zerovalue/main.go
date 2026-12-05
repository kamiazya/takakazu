// The zero-value bypass: a variable of the refined type declared without the constructor holds
// 0, from another package, and the division that trusts the refinement panics.
package main

import (
	"fmt"

	"zerovalue/refined"
)

func main() {
	_, ok := refined.New(0)
	fmt.Println("constructor refuses 0:", !ok)
	var z refined.NonZeroU32
	fmt.Println("zero value holds:", z.Get())
	defer func() {
		fmt.Println("recovered:", recover())
	}()
	fmt.Println("quotient:", refined.Div(7, z))
}
