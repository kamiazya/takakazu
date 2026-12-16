package probe

import (
	"bufio"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// Expected values come from Lean (testdata/vectors.txt and the .bin files that
// Probe/Go/Gen.lean writes to $PROBE_VECTORS). Nothing here computes an expected value with
// the code under test.

func hexWord(t *testing.T, s string) uint32 {
	t.Helper()
	v, err := strconv.ParseUint(s, 16, 32)
	if err != nil {
		t.Fatalf("bad word %q: %v", s, err)
	}
	return uint32(v)
}

type vector struct {
	model string
	in    []string
	out   string
}

func readVectors(t *testing.T) []vector {
	t.Helper()
	f, err := os.Open(filepath.Join("testdata", "vectors.txt"))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	var vs []vector
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		line := sc.Text()
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		lhs, rhs, ok := strings.Cut(line, " -> ")
		if !ok {
			t.Fatalf("bad line %q", line)
		}
		fs := strings.Fields(lhs)
		vs = append(vs, vector{fs[0], fs[1:], rhs})
	}
	return vs
}

// callDiv runs f and reports a run-time panic as "panic".
func callDiv(f func() uint32) (r string) {
	defer func() {
		if recover() != nil {
			r = "panic"
		}
	}()
	return fmt.Sprintf("%08x", f())
}

func TestFixedVectors(t *testing.T) {
	counts := map[string]int{}
	for _, v := range readVectors(t) {
		var got string
		switch v.model {
		case "xorshift":
			got = fmt.Sprintf("%08x", Xorshift(hexWord(t, v.in[0])))
		case "addwords":
			r := AddWords(hexWord(t, v.in[0]), hexWord(t, v.in[1]))
			got = fmt.Sprintf("%08x %08x", r[0], r[1])
		case "divnz_checked":
			q, err := DivNZChecked(hexWord(t, v.in[0]), NonZero{v: hexWord(t, v.in[1])})
			switch {
			case errors.Is(err, ErrZeroDivisor):
				got = "fail ErrZeroDivisor"
			case err != nil:
				got = "error " + err.Error()
			default:
				got = fmt.Sprintf("%08x", q)
			}
		case "divnz_unchecked":
			a, d := hexWord(t, v.in[0]), hexWord(t, v.in[1])
			got = callDiv(func() uint32 { return DivNZUnchecked(a, NonZero{v: d}) })
		case "muladd_tworound":
			a := math.Float32frombits(hexWord(t, v.in[0]))
			b := math.Float32frombits(hexWord(t, v.in[1]))
			c := math.Float32frombits(hexWord(t, v.in[2]))
			got = fmt.Sprintf("%08x", math.Float32bits(MulAddConv(a, b, c)))
		case "muladd_fused":
			// The fused reference on amd64: math.FMA in float64. The product of two float32
			// is exact in float64; the sum is rounded to float64, then to float32. For this
			// input the exact result 2^-24 is a float32, so the two roundings are exact.
			a := float64(math.Float32frombits(hexWord(t, v.in[0])))
			b := float64(math.Float32frombits(hexWord(t, v.in[1])))
			c := float64(math.Float32frombits(hexWord(t, v.in[2])))
			got = fmt.Sprintf("%08x", math.Float32bits(float32(math.FMA(a, b, c))))
		default:
			t.Fatalf("unknown model %q", v.model)
		}
		if got != v.out {
			t.Errorf("%s %v: got %s, want %s", v.model, v.in, got, v.out)
		}
		counts[v.model]++
	}
	t.Logf("fixed vectors checked: %v", counts)
}

func loadWords(t *testing.T, name string, width int) [][]uint32 {
	t.Helper()
	dir := os.Getenv("PROBE_VECTORS")
	if dir == "" {
		t.Fatal("PROBE_VECTORS is not set (run research/third-target-probe/run.sh)")
	}
	b, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		t.Fatal(err)
	}
	if len(b)%(4*width) != 0 {
		t.Fatalf("%s: size %d is not a multiple of %d", name, len(b), 4*width)
	}
	var rs [][]uint32
	for i := 0; i < len(b); i += 4 * width {
		r := make([]uint32, width)
		for j := range r {
			r[j] = binary.LittleEndian.Uint32(b[i+4*j:])
		}
		rs = append(rs, r)
	}
	return rs
}

func TestRandomAgreement(t *testing.T) {
	bad := 0
	report := func(name string, n, mism int) {
		t.Logf("AGREEMENT %s: %d records, %d mismatches", name, n, mism)
		bad += mism
	}
	rs := loadWords(t, "xorshift.bin", 2)
	m := 0
	for _, r := range rs {
		if Xorshift(r[0]) != r[1] {
			if m < 5 {
				t.Errorf("Xorshift(%08x) = %08x, want %08x", r[0], Xorshift(r[0]), r[1])
			}
			m++
		}
	}
	report("xorshift", len(rs), m)
	rs = loadWords(t, "addwords.bin", 4)
	m = 0
	for _, r := range rs {
		if got := AddWords(r[0], r[1]); got != [2]uint32{r[2], r[3]} {
			m++
		}
	}
	report("addwords", len(rs), m)
	rs = loadWords(t, "divnz.bin", 3)
	m = 0
	for _, r := range rs {
		q, err := DivNZChecked(r[0], NonZero{v: r[1]})
		if err != nil || q != r[2] || DivNZUnchecked(r[0], NonZero{v: r[1]}) != r[2] {
			m++
		}
	}
	report("divnz", len(rs), m)
	if bad != 0 {
		t.Fatalf("%d mismatches", bad)
	}
}

func isNaN32(w uint32) bool { return w&0x7fffffff > 0x7f800000 }

// TestMulAddRNE compares the converted form (and, as an observation, the plain form) with
// Binary32.rne two roundings, bit for bit up to NaN (any NaN equals any NaN).
func TestMulAddRNE(t *testing.T) {
	for _, f := range []string{"muladd.bin", "muladd_near1.bin"} {
		t.Run(f, func(t *testing.T) { mulAddRNE(t, f) })
	}
}

func mulAddRNE(t *testing.T, file string) {
	rs := loadWords(t, file, 4)
	conv, plain, nans := 0, 0, 0
	for _, r := range rs {
		a, b, c := math.Float32frombits(r[0]), math.Float32frombits(r[1]), math.Float32frombits(r[2])
		same := func(got uint32) bool {
			if isNaN32(r[3]) || isNaN32(got) {
				return isNaN32(r[3]) && isNaN32(got)
			}
			return got == r[3]
		}
		if isNaN32(r[3]) {
			nans++
		}
		if !same(math.Float32bits(MulAddConv(a, b, c))) {
			if conv < 5 {
				t.Errorf("MulAddConv(%08x, %08x, %08x) = %08x, want %08x", r[0], r[1], r[2],
					math.Float32bits(MulAddConv(a, b, c)), r[3])
			}
			conv++
		}
		if !same(math.Float32bits(MulAddPlain(a, b, c))) {
			plain++
		}
	}
	t.Logf("AGREEMENT muladd_conv %s: %d records (%d NaN expected), %d mismatches", file, len(rs), nans, conv)
	t.Logf("OBSERVATION muladd_plain (amd64) %s: %d records, %d mismatches", file, len(rs), plain)
}

// Control 2: the zero value of NonZero, made without NewNonZero inside the package.
func TestZeroValueBypassInside(t *testing.T) {
	var d NonZero
	if _, err := NewNonZero(0); !errors.Is(err, ErrZeroDivisor) {
		t.Fatalf("NewNonZero(0) did not refuse: %v", err)
	}
	if _, err := DivNZChecked(7, d); !errors.Is(err, ErrZeroDivisor) {
		t.Errorf("checked variant: want ErrZeroDivisor, got %v", err)
	}
	if got := callDiv(func() uint32 { return DivNZUnchecked(7, d) }); got != "panic" {
		t.Errorf("unchecked variant: want a panic, got %s", got)
	}
	t.Log("CONTROL2 inside: var d NonZero -> checked: ErrZeroDivisor, unchecked: panic")
}

// Control 3 (documentation): in Go a shift count of 32 or more gives 0 at run time.
func TestShift40IsZero(t *testing.T) {
	x, k := uint32(0xDEADBEEF), uint32(40)
	if x<<k != 0 || x>>k != 0 {
		t.Fatalf("x<<40 = %08x, x>>40 = %08x", x<<k, x>>k)
	}
	t.Log("CONTROL3 go: x<<40 == 0 and x>>40 == 0 at run time")
}

// Control 5 (run time): an unrefined division by zero panics.
func TestPlainDivZeroPanics(t *testing.T) {
	a, d := uint32(7), uint32(0)
	if got := callDiv(func() uint32 { return a / d }); got != "panic" {
		t.Fatalf("a / 0 = %s, want a panic", got)
	}
	t.Log("CONTROL5 go: 7 / 0 panics (runtime error: integer divide by zero)")
}

// H1 with the test vectors of the existing Rust lowering: the xorshift32 oracle of
// tests/generation (Reference.step evaluated by compiled Lean on 64 boundary inputs and 1024
// splitmix64 inputs), compared as the Rust test rust_matches_lean_vectors does (u32 equality
// per row).
func TestExistingRustVectors(t *testing.T) {
	path := filepath.Join("..", "..", "..", "tests", "generation", "expected", "src", "random",
		"xorshift32", "vectors.txt")
	f, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	n, m := 0, 0
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		line := sc.Text()
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		fs := strings.Fields(line)
		if len(fs) != 2 {
			t.Fatalf("bad row %q", line)
		}
		in, want := hexWord(t, fs[0]), hexWord(t, fs[1])
		if got := Xorshift(in); got != want {
			t.Errorf("Xorshift(%08x) = %08x, want %08x", in, got, want)
			m++
		}
		n++
	}
	if n != 1088 {
		t.Fatalf("expected 1088 rows (64 boundary + 1024 random), read %d", n)
	}
	t.Logf("AGREEMENT xorshift rust-oracle (tests/generation): %d rows, %d mismatches", n, m)
}
