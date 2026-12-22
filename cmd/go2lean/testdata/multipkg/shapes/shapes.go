// Package shapes has the types that package usebox uses in its structs
// and parameters (issue #146).
package shapes

// Box is a box.
type Box struct {
	W, H int
}

// Kind is a kind of shape.
type Kind int

// Square is a kind.
const Square Kind = 2
