// Package typs has types with String and Error methods, which other
// packages give to package a (issue #731): the purity of each method is
// decided in the translation of this package.
package typs

import "strconv"

// Cents has a pure String method.
type Cents int64

func (c Cents) String() string { return strconv.FormatInt(int64(c), 10) + "c" }

// NotFound has a pure Error method with a pointer receiver.
type NotFound struct{ Key string }

func (e *NotFound) Error() string { return "not found: " + e.Key }

// count is a variable of the package.
var count int

// Counted has a String method that reads a variable of the package.
type Counted int

func (c Counted) String() string { return strconv.Itoa(int(c) + count) }

// Wrap has a String method that calls an interface method: an importer
// can put a value of its own type in it, which this package does not see.
type Wrap struct{ Err error }

func (w Wrap) String() string { return "[" + w.Err.Error() + "]" }
