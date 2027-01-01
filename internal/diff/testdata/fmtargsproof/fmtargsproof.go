// Package fmtargsproof: a proof knows nothing of the text of
// fmt.Sprintf(format, args...) (issue #1630). The proofs of the functions Bad…
// fail.
package fmtargsproof

import "fmt"

//lean:requires n < 100
//lean:ensures result == n+1
func Length(n int, args ...any) int {
	_ = fmt.Sprintf("%v", args...)
	return n + 1
}

//lean:ensures result
func BadSame(args ...any) bool {
	return fmt.Sprintf("%v", args...) == fmt.Sprintf("%v", args...)
}

//lean:ensures result == "a"
func BadConstant(args ...any) string {
	return fmt.Sprintf("a", args...)
}

//lean:ensures result <= 1000
func BadLength(args ...any) int {
	return len(fmt.Sprintf("a", args...))
}
