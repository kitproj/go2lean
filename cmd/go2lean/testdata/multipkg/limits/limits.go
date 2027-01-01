// Package limits has constant package-level variables.
package limits

var (
	Limit = 10
	Next  = Limit + 1
	Name  = "abc"
	Flag  = true
)

type Point struct{ X, Y int }

var Origin = Point{1, 2}

// Table is not a value that the proofs unfold by themselves.
var Table = [3]int{1, 2, 3}

//lean:ensures result == 11
func Get() int { return Next }
