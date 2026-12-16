package probe_test

import (
	"errors"
	"testing"

	"example.com/probe"
)

// Control 2 from another package: the zero value and a struct literal with the field left out
// both compile, and both hold 0.
func TestZeroValueBypassOutside(t *testing.T) {
	var d1 probe.NonZero
	d2 := probe.NonZero{}
	for i, d := range []probe.NonZero{d1, d2} {
		if _, err := probe.DivNZChecked(7, d); !errors.Is(err, probe.ErrZeroDivisor) {
			t.Errorf("case %d checked: want ErrZeroDivisor, got %v", i, err)
		}
		panicked := func() (p bool) {
			defer func() { p = recover() != nil }()
			probe.DivNZUnchecked(7, d)
			return
		}()
		if !panicked {
			t.Errorf("case %d unchecked: want a panic (the zero reached the division)", i)
		}
	}
	t.Log("CONTROL2 outside: var d probe.NonZero and probe.NonZero{} -> checked: ErrZeroDivisor, unchecked: panic")
}
