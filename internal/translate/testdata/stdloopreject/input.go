package stdloopreject

import (
	"slices"
	"strings"
)

//lean:ensures true
func Defer(s string) (n int) {
	for line := range strings.Lines(s) {
		defer func() { n += len(line) }()
	}
	return n
}

//lean:ensures true
func Assign(s string) string {
	line := ""
	for line = range strings.Lines(s) {
	}
	return line
}

// Write changes the slice through a chunk.
//
//lean:ensures true
func Write(s []int) {
	for c := range slices.Chunk(s, 2) {
		c[0] = 1
	}
}
