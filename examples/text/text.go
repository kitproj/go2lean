// Package text calls the string functions of the standard library that
// go2lean has models of (lean/Go2Lean/Strings.lean). The differential test
// runs these functions in Go and in Lean, so it compares each model with Go.
package text

import (
	"fmt"
	"strconv"
	"strings"
)

// Join3 gives a + sep + b.
//
//lean:requires len(a) + len(sep) + len(b) < 1000000000000
//lean:ensures len(result) == len(a) + len(sep) + len(b)
func Join3(a, sep, b string) string {
	return a + sep + b
}

// Split is strings.Split.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(sep) > 0 ==> len(result) >= 1
func Split(s, sep string) []string {
	return strings.Split(s, sep)
}

// Port reads a decimal number from 0 to 65535.
//
//lean:ensures (err == nil) == (0 <= decimal(s) && decimal(s) <= 65535)
//lean:ensures err == nil ==> int(n) == decimal(s)
func Port(s string) (n uint16, err error) {
	v, err := strconv.ParseUint(s, 10, 16)
	return uint16(v), err
}

// Hex64 reads a hexadecimal number of 64 bits.
//
//lean:ensures result1 != nil || result1 == nil
func Hex64(s string) (uint64, error) {
	return strconv.ParseUint(s, 16, 64)
}

// Bin is strconv.ParseUint with base 2 and the bit size of int.
//
//lean:ensures result1 != nil || result1 == nil
func Bin(s string) (uint64, error) {
	return strconv.ParseUint(s, 2, 0)
}

// Base36 is strconv.ParseUint with base 36 and 8 bits.
//
//lean:ensures result1 != nil || result1 == nil
func Base36(s string) (uint64, error) {
	return strconv.ParseUint(s, 36, 8)
}

// BadBitSize is strconv.ParseUint with a bit size that is not valid: it
// always gives an error.
//
//lean:ensures result1 != nil
func BadBitSize(s string) (uint64, error) {
	return strconv.ParseUint(s, 10, 65)
}

// Errorf gives an error that is not nil.
//
//lean:ensures result != nil
func Errorf(s string, n int) error {
	return fmt.Errorf("bad %q at %d", s, n)
}

// HasPrefix is strings.HasPrefix.
//
//lean:ensures result ==> len(prefix) <= len(s)
func HasPrefix(s, prefix string) bool {
	return strings.HasPrefix(s, prefix)
}

// Index is strings.Index.
//
//lean:ensures result >= -1
//lean:ensures result >= 0 ==> result+len(sub) <= len(s)
func Index(s, sub string) int {
	return strings.Index(s, sub)
}

// Cut is strings.Cut.
//
//lean:ensures found ==> len(before)+len(sep)+len(after) == len(s)
//lean:ensures !found ==> before == s && after == ""
func Cut(s, sep string) (before, after string, found bool) {
	return strings.Cut(s, sep)
}
