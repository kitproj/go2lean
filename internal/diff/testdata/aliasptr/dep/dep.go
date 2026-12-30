// Package dep has an alias of a pointer type.
package dep

type T struct{ X, Y int }

type P = *T

type I = *int
