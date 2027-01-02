package translate

import (
	"strings"
	"testing"
)

// TestCallDepth: a call writes only down to the level of its deepest write, so a name of the memory
// below that is no error, such as the old value of a map entry that the call replaces.
func TestCallDepth(t *testing.T) {
	const head = `package p

import "slices"

type S struct{ a []int }

type T struct {
	m  map[int][]int
	r  [][]int
	rr [][][]int
	s  S
	p  *S
	n  *N
}

func sorted(r []int) { slices.Sort(r) }

func elem(r [][]int) { r[0] = nil }

func inner(r [][]int) { r[0][0] = 1 }

func field(s *S) { s.a = nil }

func fieldElem(s *S) { s.a[0] = 1 }

type N struct {
	kids []N
	v    []int
}

// walk goes one level deeper in each call.
//
//lean:decreases k
func (n *N) walk(k int) {
	if k > 0 {
		n.kids[0].walk(k - 1)
		return
	}
	n.v = nil
}

//lean:trusted
//lean:ensures true
func trusted(r [][][]int) { r[0][0][0] = 1 }

type W struct{ rr [][][]int }

`
	for name, tc := range map[string]struct {
		typ, get, set string
		deep          bool // the call can write the memory of v
	}{
		"an entry":                         {"[]int", "t.m[0]", "t.m[0] = nil", false},
		"a delete":                         {"[]int", "t.m[0]", "delete(t.m, 0)", false},
		"the field":                        {"[]int", "t.m[0]", "t.m = nil", false},
		"through the entry":                {"[]int", "t.m[0]", "t.m[0][0] = 1", true},
		"first an entry, then through it":  {"[]int", "t.m[0]", "t.m[0] = nil; t.m[0][0] = 1", true},
		"a method that calls itself":       {"[]int", "t.n.kids[0].kids[0].v", "t.n.walk(5)", true},
		"a name of the place":              {"[]int", "t.rr[0][0]", "q := t.rr[0]; q[0][0] = 1", true},
		"a new struct with the slice":      {"[]int", "t.rr[0][0]", "w := &W{rr: t.rr}; w.rr[0][0][0] = 1", true},
		"a trusted function":               {"[]int", "t.rr[0][0]", "trusted(t.rr)", true},
		"an entry of the map itself":       {"map[int][]int", "t.m", "t.m[0] = nil", true},
		"an element":                       {"[]int", "t.r[0]", "t.r[0] = nil", false},
		"through the element":              {"[]int", "t.r[0]", "t.r[0][0] = 1", true},
		"an element of the slice itself":   {"[][]int", "t.r", "t.r[0] = nil", true},
		"two below":                        {"[]int", "t.rr[0][0]", "t.rr[0][0] = nil", false},
		"two below, from one below":        {"[][]int", "t.rr[0]", "t.rr[0][0] = nil", true},
		"three below, from two":            {"[]int", "t.rr[0][0]", "t.rr[0][0][0] = 1", true},
		"copy of the elements":             {"[]int", "t.r[0]", "copy(t.r, [][]int{{1}})", false},
		"copy in an element":               {"[]int", "t.r[0]", "copy(t.r[0], []int{1})", true},
		"a loop over the elements":         {"[]int", "t.r[0]", "for i := range t.r { t.r[i] = nil }", false},
		"a loop that writes through":       {"[]int", "t.r[0]", "for i := range t.r { t.r[i][0] = 1 }", true},
		"a local that is an element":       {"[]int", "t.r[0]", "for _, x := range t.r { x[0] = 1 }", true},
		"an insert in an element":          {"[]int", "t.r[0]", "t.r[0] = slices.Insert(t.r[0], 0, 1)", true},
		"a delete in an element":           {"[]int", "t.r[0]", "t.r[0] = slices.Delete(t.r[0], 0, 1)", true},
		"an append to a part":              {"[]int", "t.r[0]", "t.r[0] = append(t.r[0][:0], 1)", true},
		"a sort of an element":             {"[]int", "t.r[0]", "slices.Sort(t.r[0])", true},
		"a call that sorts an element":     {"[]int", "t.r[0]", "sorted(t.r[0])", true},
		"a call for the elements":          {"[]int", "t.r[0]", "elem(t.r)", false},
		"a call that writes through":       {"[]int", "t.r[0]", "inner(t.r)", true},
		"a call for one below":             {"[]int", "t.rr[0][0]", "elem(t.rr[0])", false},
		"a call through one below":         {"[]int", "t.rr[0][0]", "inner(t.rr[0])", true},
		"a field of a struct":              {"[]int", "t.s.a", "field(&t.s)", false},
		"an element of a field":            {"[]int", "t.s.a", "fieldElem(&t.s)", true},
		"a field behind a pointer":         {"[]int", "t.p.a", "field(t.p)", false},
		"through a field behind a pointer": {"[]int", "t.p.a", "fieldElem(t.p)", true},
	} {
		t.Run(name, func(t *testing.T) {
			code := head + "func (t *T) get() (v " + tc.typ + ", ok bool) { v = " + tc.get + "; return v, true }\n\nfunc (t *T) set() {\n\t" + tc.set + "\n}\n\n" +
				"// The model has only what a contract reaches.\n//\n//lean:requires t != nil\nfunc F(t *T) (v " + tc.typ + ", ok bool) { v, ok = t.get(); t.set(); return }\n"
			_, err := Sources(map[string][]byte{"p.go": []byte(code)}, Options{})
			got := err != nil && (strings.Contains(err.Error(), "second name") || strings.Contains(err.Error(), "a write through a copy"))
			if got != tc.deep || err != nil && !got {
				t.Errorf("the error is %v, want one of shared memory: %v", err, tc.deep)
			}
		})
	}
}
