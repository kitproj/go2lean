// Package trustedinputmore has //lean:trusted functions that read an input in a less usual form
// (issue #897): the order of a map, or an address. They are in GoIO. The
// functions with a name that starts with ok read none.
package trustedinputmore

import (
	"fmt"
	"maps"
	"reflect"
	"strings"
)

func drop(k string, v int) bool { return v == 0 }

//lean:trusted
func maprange2(m map[string]int) (x int) {
	for _, x = range m {
	}
	return x
}

//lean:trusted
func maprangek(m map[string]int) (k string) {
	for k = range m {
	}
	return k
}

//lean:trusted
func delfunc(m map[string]int) (s string) {
	c := maps.Clone(m)
	maps.DeleteFunc(c, func(k string, v int) bool { s += k; return false })
	return s
}

//lean:trusted
func eqfunc(m map[string]int) (s string) {
	maps.EqualFunc(m, m, func(v, w int) bool { s += string(rune(v)); return true })
	return s
}

//lean:trusted
func delcall(m map[string]int) int { c := maps.Clone(m); maps.DeleteFunc(c, drop); return len(c) }

//lean:trusted
func sprintval(p *int) string { f := fmt.Sprint; return f(p) }

//lean:trusted
func denan(p, q *float64) bool { return reflect.DeepEqual(p, q) }

//lean:trusted
func denans(p, q map[string]float64) bool { return reflect.DeepEqual(p, q) }

//lean:trusted
func okblank(m map[string]int) (n int) {
	for _, _ = range m {
		n++
	}
	return n
}

//lean:trusted
func okdel(m map[string]int) int {
	c := maps.Clone(m)
	maps.DeleteFunc(c, func(k string, v int) bool { w := v; w++; return w == 0 || strings.HasPrefix(k, "a") })
	return len(c)
}

//lean:trusted
func okeq(m, n map[string]int) bool {
	return maps.EqualFunc(m, n, func(v, w int) bool { return -v == -w })
}

//lean:trusted
func okde(p, q *int) bool { return reflect.DeepEqual(p, q) }

//lean:trusted
func okdef(p, q float64) bool { return reflect.DeepEqual(p, q) }
