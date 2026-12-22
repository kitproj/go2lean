// Package iface has a String method that calls a method of an interface.
// The only type of this package that implements it has a pure method, but
// a package that imports this one can have another, which this package
// does not see: so for the importers the method is not pure (issue #731).
package iface

import "strconv"

// Namer has a name.
type Namer interface{ Name() string }

// Fixed is the implementation of this package.
type Fixed int

// Name implements Namer.
func (f Fixed) Name() string { return strconv.Itoa(int(f)) }

// Code calls Name through the interface.
type Code int

func (c Code) String() string {
	var n Namer = Fixed(c)
	return n.Name()
}
