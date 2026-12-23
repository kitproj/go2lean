// Package trustcarry has a //lean:trusted function whose result can hide the
// memory of its parameter in an error type of another package (issue #909).
package trustcarry

import "example.com/fmtcross/deptrust"

//lean:trusted
func Err(s []int) error { return deptrust.Wrap(s) }
