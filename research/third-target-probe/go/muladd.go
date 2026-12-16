package probe

// Model 4, handwritten (not generated). See Probe/Go/Float.lean.

// MulAddPlain is a*b + c with no conversion: the Go specification permits fusing it.
func MulAddPlain(a, b, c float32) float32 {
	return a*b + c
}

// MulAddConv is float32(a*b) + c: the explicit conversion rounds the product.
func MulAddConv(a, b, c float32) float32 {
	return float32(a*b) + c
}
