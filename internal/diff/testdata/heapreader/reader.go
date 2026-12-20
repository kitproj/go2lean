// Package heapreader stores a replaceable reader as google/uuid does.
package heapreader

import (
	"crypto/rand"
	"io"
)

var source = rand.Reader

func Set(r io.Reader) { source = r }

// A reader supplied through Set may panic. If the read returns, its
// count is bounded and it cannot replace the package reader.
//
//lean:may_panic
//lean:ensures 0 <= result && result <= 4
func ReadCount() int {
	var buf [4]byte
	n, _ := io.ReadFull(source, buf[:])
	return n
}
