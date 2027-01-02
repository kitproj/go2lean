package translate

import (
	"path/filepath"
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

func (t *T) up() { t.s.a, t.rr[0][0] = t.rr[0][0], t.s.a }

func (t *T) setA() { t.s.a[0] = 1 }

func (t *T) both() { t.up(); t.setA() }

func (t *T) keep(a []int) { t.s.a = a }

// The write through q is one that the check does not follow.
func (t *T) local() { q := t.p; t.p = nil; q.a[0] = 1 }

func (t *T) local2() { t.local() }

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
		"a swap up, then a write":          {"[]int", "t.rr[0][0]", "t.s.a, t.rr[0][0] = t.rr[0][0], t.s.a; t.s.a[0] = 1", true},
		"a swap up in a call":              {"[]int", "t.rr[0][0]", "t.up(); t.s.a[0] = 1", true},
		"a write in a call after a swap":   {"[]int", "t.rr[0][0]", "t.s.a, t.rr[0][0] = t.rr[0][0], t.s.a; t.setA()", true},
		"both in calls":                    {"[]int", "t.rr[0][0]", "t.up(); t.setA()", true},
		"both in calls, one call up":       {"[]int", "t.rr[0][0]", "t.both()", true},
		"a swap of structs":                {"[]int", "t.p.a", "*t.p, t.s = t.s, *t.p; t.s.a[0] = 1", true},
		"a swap at one depth":              {"[]int", "t.r[0]", "t.r[0], t.r[1] = t.r[1], t.r[0]", false},
		"a store of another value":         {"[]int", "t.m[0]", "t.keep([]int{1})", false},
		"a local that is not followed":     {"[]int", "t.p.a", "t.local()", true},
		"the same, one call up":            {"[]int", "t.p.a", "t.local2()", true},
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

// TestCallDepthPackage: the depth of a call of another package of the module, also where the write is
// in a function that this one calls.
func TestCallDepthPackage(t *testing.T) {
	const lib = `package lib

type T struct {
	A []int
	R [][]int
}

func (t *T) Row(i int) (v []int, ok bool) { return t.R[i], true }

func (t *T) Put(y int) { t.R[0] = []int{y} }

func (t *T) Put2(y int) { t.Put(y) }

func (t *T) Thru(y int) { t.R[0][0] = y }

func (t *T) Thru2(y int) { t.Thru(y) }

func (t *T) Up() { t.A, t.R[0] = t.R[0], t.A }

func (t *T) SetA(y int) { t.A[0] = y }

func (t *T) UpSet(y int) { t.Up(); t.SetA(y) }

func (t *T) local(y int) { q := t.R; t.R = nil; q[0][0] = y }

func (t *T) Local2(y int) { t.local(y) }

func Gen[V any](s [][]V, v []V) { s[0] = v }

func GenThru[V any](s [][]V, v V) { s[0][0] = v }
`
	for call, deep := range map[string]bool{
		"t.Put(y)": false, "t.Put2(y)": false, "t.Thru(y)": true, "t.Thru2(y)": true, "t.Up(); t.SetA(y)": true,
		"t.UpSet(y)": true, "t.Local2(y)": true, "t.SetA(y)": false, "lib.Gen(t.R, []int{y})": false, "lib.GenThru(t.R, y)": true,
	} {
		t.Run(call, func(t *testing.T) {
			dir := writeFiles(t, map[string]string{
				"go.mod":     "module m\n\ngo 1.24\n",
				"lib/lib.go": lib,
				"top/top.go": "package top\n\nimport \"m/lib\"\n\nfunc F(t *lib.T, y int) (v []int, ok bool) { v, ok = t.Row(0); " + call + "; return }\n",
			})
			_, err := Dir(filepath.Join(dir, "top"), Options{})
			if got := err != nil && strings.Contains(err.Error(), "second name, v"); got != deep || err != nil && !got {
				t.Errorf("the error is %v, want one of v: %v", err, deep)
			}
		})
	}
}
