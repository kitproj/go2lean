// Package bad reads variables of package lib that are not constants of its
// model: each is an error with the reason.
package bad

import "example.com/depvars/lib"

// Hits reads a variable that a function of lib changes.
//
//lean:ensures true
func Hits() int { return lib.Hits }

// Mode reads a variable that another package writes.
//
//lean:ensures true
func Mode() int { return lib.Mode }
