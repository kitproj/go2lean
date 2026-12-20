// Package pkgstatereader has an io.Reader that functions change, as the
// source of random bytes of google/uuid (issue #489): the variable is a field
// of the state, and it is only the reader of io.ReadFull or the target of an
// assignment from a source that the model has.
package pkgstatereader

import (
	"crypto/rand"
	"io"
)

var (
	rander = rand.Reader
	count  int
)

// SetRand changes the source.
//
//lean:ensures true
func SetRand(r io.Reader) {
	rander = r
	count++
}

// Reset gives the default source back.
//
//lean:ensures true
func Reset() {
	rander = rand.Reader
}

// Fill reads from the source. The model does not know the bytes, and the
// source is the same afterwards.
//
//lean:ensures true
func Fill() int {
	var b [8]byte
	k, err := io.ReadFull(rander, b[:])
	if err != nil {
		return -1
	}
	count++
	return k + count
}

// All reads the rest of the source.
//
//lean:ensures true
func All() int {
	b, err := io.ReadAll(rander)
	if err != nil {
		return -1
	}
	return len(b)
}

// fillFrom reads from the reader that it gets.
func fillFrom(r io.Reader) int {
	var b [4]byte
	k, err := io.ReadFull(r, b[:])
	if err != nil {
		return -1
	}
	return k
}

// Via gives the variable to a function of the package: a copy of the value.
//
//lean:ensures true
func Via() int {
	return fillFrom(rander)
}
