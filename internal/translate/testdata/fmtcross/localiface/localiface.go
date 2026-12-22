// Package localiface prints a value whose type is local to a function of
// another package: its String method is judged as for a type of that package
// (issues #731, #809).
package localiface

import (
	"fmt"

	"example.com/fmtcross/deplocaliface"
)

//lean:ensures true
func Run() { fmt.Println(deplocaliface.New()) }
