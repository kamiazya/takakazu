// The vector runner of the third-target-probe experiment, written by hand. It is built with the
// Go file that the Lean report emits and with one table (table_models.go or
// table_difference.go), and reads the vectors that the Lean report computes: one line per
// input, the function name, the arguments and the expected value, in decimal. It prints the
// number of inputs and of mismatches, per function and in total, and exits with code 1 on a
// mismatch or a malformed line. A function that has a hand-written reference in the table is
// also compared with that reference.
package main

import (
	"bufio"
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
)

type entry struct {
	arity int
	fn    func([]uint32) uint32
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: harness VECTORS")
		os.Exit(2)
	}
	f, err := os.Open(os.Args[1])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	defer f.Close()
	fns, refs := table()
	inputs := map[string]int{}
	mismatches := map[string]int{}
	refInputs, refMismatches := 0, 0
	total, totalBad := 0, 0
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		fields := strings.Fields(sc.Text())
		if len(fields) == 0 {
			continue
		}
		e, ok := fns[fields[0]]
		if !ok || len(fields) != e.arity+2 {
			fmt.Fprintln(os.Stderr, "malformed line:", sc.Text())
			os.Exit(1)
		}
		vals := make([]uint32, 0, e.arity+1)
		for _, s := range fields[1:] {
			v, err := strconv.ParseUint(s, 10, 32)
			if err != nil {
				fmt.Fprintln(os.Stderr, "malformed value:", sc.Text())
				os.Exit(1)
			}
			vals = append(vals, uint32(v))
		}
		args, want := vals[:e.arity], vals[e.arity]
		inputs[fields[0]]++
		total++
		if got := e.fn(args); got != want {
			mismatches[fields[0]]++
			totalBad++
			fmt.Fprintf(os.Stderr, "mismatch: %s got %d\n", sc.Text(), got)
		}
		if r, ok := refs[fields[0]]; ok {
			refInputs++
			if got := r(args); got != want {
				refMismatches++
				fmt.Fprintf(os.Stderr, "hand-written reference mismatch: %s got %d\n", sc.Text(), got)
			}
		}
	}
	if err := sc.Err(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	names := make([]string, 0, len(inputs))
	for n := range inputs {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		fmt.Printf("function %s inputs %d mismatches %d\n", n, inputs[n], mismatches[n])
	}
	fmt.Printf("handwritten inputs %d mismatches %d\n", refInputs, refMismatches)
	fmt.Printf("total inputs %d mismatches %d\n", total, totalBad)
	if totalBad != 0 || refMismatches != 0 || total == 0 {
		os.Exit(1)
	}
}
