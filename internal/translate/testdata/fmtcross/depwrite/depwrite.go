// Package depwrite gives a slice to a method of an interface of the library (issue #911).
package depwrite

import "io"

// Copy writes b to w.
func Copy(w io.Writer, b []byte) { w.Write(b) }

// Fill reads from r into b.
func Fill(r io.Reader, b []byte) { r.Read(b) }
