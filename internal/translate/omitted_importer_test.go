package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestImporterNodes has a package with a node in a variable that changes, and another package of
// the module that gives it a node. It tells if the node can share memory with other code, which
// can then give the same memory to F (issue #1532).
func TestImporterNodes(t *testing.T) {
	const k = `package k

//lean:heap
type Node struct {
	B    []byte
	M    map[int]int
	N    int
	Next *Node
}

var top *Node

SETfunc Set(p *Node) { top = p }

//lean:ensures true
func Top() *Node { return top }

//lean:may_panic
//lean:ensures true
func bump() {
	if top != nil && len(top.B) > 0 {
		top.B[0] = 1
	}
}

//lean:requires len(b) == 1
//lean:may_panic
//lean:ensures r == 0
func F(b []byte) (r byte) {
	b[0] = 0
	bump()
	return b[0]
}
`
	const plain = "package k\n\n//lean:heap\ntype Node struct {\n\tN int\n\tS string\n}\n\nvar top *Node\n\nfunc Set(p *Node) { top = p }\n\n//lean:ensures true\nfunc Has() bool { return top != nil }\n\n//lean:ensures true\nfunc Top() *Node { return top }\n\n//lean:requires q != nil\n//lean:may_panic\n//lean:ensures r\nfunc G(q *int) (r bool) { x := top.N; *q++; return x == top.N }\n"
	const nostate = "package k\n\n//lean:heap\ntype Node struct {\n\tB []byte\n\tN int\n}\n\n//lean:requires p != nil\n//lean:ensures true\nfunc Num(p *Node) int { return p.N }\n"
	const generic = "package k\n\n//lean:heap\ntype Node[T any] struct {\n\tB []byte\n\tV T\n}\n\nvar top *Node[int]\n\n//lean:ensures true\nfunc Set(p *Node[int]) { top = p }\n\n//lean:ensures true\nfunc Has() bool { return top != nil }\n"
	for _, tc := range []struct {
		k, app string
		bad    bool
	}{
		{k, "func H(b []byte) { k.Set(&k.Node{B: b}) }", true},
		{generic, "func H(b []byte) { k.Set(&k.Node[int]{B: b}) }", true},
		{generic, "func H(b []byte) { k.Set(mk[int](b)) }\n\nfunc mk[T any](b []byte) *k.Node[T] { return &k.Node[T]{B: b} }", true},
		{generic, "func H(b []byte) { k.Set(&k.Node[int]{B: slices.Clone(b)}) }", false},
		{k, "func H(b []byte) { p := &k.Node{}; p.B = b; k.Set(p) }", true},
		{k, "func H(b []byte) { k.Top().B = b }", true},
		{k, "func H(b []byte) { *k.Top() = k.Node{B: b} }", true},
		{k, "func H(b []byte) { p := new(k.Node); p.B = b[:1]; k.Set(p) }", true},
		{k, "func H() []byte { b := make([]byte, 1); k.Set(&k.Node{B: b}); return b }", true},
		{k, "func H() byte { b := make([]byte, 1); k.Set(&k.Node{B: b}); return k.F(b) }", true},
		{k, "func H() []byte { return k.Top().B }", true},
		{k, "func H() byte { return k.F(k.Top().B) }", true},
		{k, "func H() *int { return &k.Top().N }", true},
		{k, "func H(m map[int]int) { k.Set(&k.Node{M: m}) }", true},
		{k, "func H(b []byte) { k.Set(mk(b)) }\n\nfunc mk(b []byte) *k.Node { return &k.Node{B: b} }", true},
		{k, "var H = func(b []byte) { k.Set(&k.Node{B: b}) }", true},
		{k, "func init() { k.Set(&k.Node{B: buf}) }\n\nvar buf = make([]byte, 1)\n\nfunc Buf() []byte { return buf }", true},
		{k, "func H(b []byte) { f := k.Set; f(&k.Node{B: b}) }", true},
		{k, "func H(b []byte) { ps := []*k.Node{{B: b}}; k.Set(ps[0]) }", true},
		{k, "func H(b []byte) { type N k.Node; p := &N{B: b}; k.Set((*k.Node)(p)) }", true},
		{k, "func H(b []byte) { reflect.ValueOf(k.Top()).Elem().Field(0).SetBytes(b) }", true},
		{k, "func H(b []byte) { b2 := &k.Top().B; *b2 = b }", true},
		{k, "type T struct{ p *k.Node }\n\nfunc (t T) Put(b []byte) { t.p.B = b }", true},

		{k, "func H(b []byte) { k.Set(&k.Node{B: slices.Clone(b)}) }", false},
		{k, "func H() { k.Set(&k.Node{B: make([]byte, 1), M: map[int]int{}}) }", false},
		{k, "func H() { k.Set(&k.Node{N: 1, Next: k.Top()}) }", false},
		{k, "func H() int { return len(k.Top().B) }", false},
		{k, "func H() { k.Top().B[0] = 1 }", false},
		{k, "func H(b []byte) byte { return k.F(b) }", false},
		{k, "type T struct{ B []byte }\n\nfunc H(b []byte) *T { k.Set(nil); return &T{B: b} }", false},
		{k, "func H() { f := k.Set; f(&k.Node{B: make([]byte, 1)}) }", false},
		{plain, "func H() bool { return k.G(&k.Top().N) }", true},
		{plain, "func H() { p := k.Top(); q := &p.N; k.G(q) }", true},
		{k, "//lean:heap\ntype M struct{ B []byte }\n\nvar m *M\n\nfunc H(b []byte) { println(k.F(slices.Clone(b))); m = &M{B: b} }", false},
		{plain, "func H(n int, s string) { k.Set(&k.Node{N: n, S: s}) }", false},
		{nostate, "func H(b []byte) int { return k.Num(&k.Node{B: b}) }", false},
	} {
		for _, contract := range []string{"", "//lean:ensures true\n"} {
			src := "package app\n\nimport \"m/k\"\n\n"
			if strings.Contains(tc.app, "slices.") {
				src += "import \"slices\"\n\n"
			}
			if strings.Contains(tc.app, "reflect.") {
				src += "import \"reflect\"\n\n"
			}
			files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": strings.ReplaceAll(tc.k, "SET", contract), "app/a.go": src + tc.app + "\n"}
			_, err := Dir(filepath.Join(writeFiles(t, files), "k"), Options{})
			if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1532")) || !tc.bad && err != nil {
				t.Errorf("%s (Set with %q)\n\terror = %v, want an error: %v", tc.app, contract, err, tc.bad)
			}
		}
	}
}

// TestImporterNodesBelow checks a package that uses the state of the package with the node, which
// a third one gives a node.
func TestImporterNodesBelow(t *testing.T) {
	const k = "package k\n\n//lean:heap\ntype Node struct {\n\tB []byte\n\tN int\n}\n\nvar top *Node\n\n//lean:ensures true\nfunc Set(p *Node) { top = p }\n\n//lean:may_panic\n//lean:ensures true\nfunc Bump() {\n\tif top != nil && len(top.B) > 0 {\n\t\ttop.B[0] = 1\n\t}\n}\n"
	const use = "package use\n\nimport \"m/k\"\n\n//lean:requires len(b) == 1\n//lean:may_panic\n//lean:ensures r == 0\nfunc F(b []byte) (r byte) {\n\tb[0] = 0\n\tk.Bump()\n\treturn b[0]\n}\n"
	for arg, bad := range map[string]bool{"b": true, "nil": false} {
		app := "package app\n\nimport \"m/k\"\n\nfunc H(b []byte) { k.Set(&k.Node{B: " + arg + "}) }\n"
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": k, "use/u.go": use, "app/a.go": app})
		_, err := Dir(filepath.Join(dir, "use"), Options{})
		if bad != (err != nil) {
			t.Errorf("B: %s: error = %v, want an error: %v", arg, err, bad)
		}
		t.Log(err)
	}
}

// TestImporterTexts has a package with a string in a variable that changes, and another package of
// the module that gives it a string. It tells if unsafe can have made that string of a slice.
func TestImporterTexts(t *testing.T) {
	const k = "package k\n\nvar last string\n\n//lean:ensures true\nfunc Set(s string) { last = s }\n\n//lean:ensures true\nfunc Len() int { return len(last) }\n\n//lean:ensures true\nfunc Num(n int) int { return n }\n"
	const mid = "package mid\n\nimport \"m/k\"\n\nfunc Put(s string) { k.Set(s) }\n"
	const conv = "package conv\n\nimport \"unsafe\"\n\nfunc B2s(b []byte) string { return unsafe.String(&b[0], len(b)) }\n"
	for _, tc := range []struct {
		app string
		bad bool
	}{
		{"func H(b []byte) { k.Set(unsafe.String(&b[0], len(b))) }", true},
		{"func H(b []byte) { k.Set(*(*string)(unsafe.Pointer(&b))) }", true},
		{"func H(b []byte) { k.Set(b2s(b)) }\n\nfunc b2s(b []byte) string { return unsafe.String(&b[0], len(b)) }", true},
		{"func H(b []byte) { put(unsafe.String(&b[0], len(b))) }\n\nfunc put(s string) { k.Set(s) }", true},
		{"func H(b []byte) { mid.Put(unsafe.String(&b[0], len(b))) }", true},
		{"func H(b []byte) { k.Set(conv.B2s(b)) }", true},
		{"func H(b []byte) { f := k.Set; f(unsafe.String(&b[0], len(b))) }", true},

		{"func H(b []byte) { k.Set(string(b)) }", false},
		{"func H(b []byte) { println(unsafe.String(&b[0], len(b))); k.Set(string(b)) }", false},
		{"func H(b []byte) { println(conv.B2s(b)); k.Set(string(b)) }", false},
		{"func H(b []byte) string { println(k.Num(1)); return unsafe.String(&b[0], len(b)) }", false},
		{"type T struct{ s string }\n\nfunc (t *T) Put(b []byte) { println(k.Num(1)); t.s = unsafe.String(&b[0], len(b)) }", false},
	} {
		src := "package app\n\n"
		for _, imp := range []string{"unsafe", "m/k", "m/mid", "m/conv"} {
			if strings.Contains(tc.app, imp[strings.LastIndex(imp, "/")+1:]+".") {
				src += "import \"" + imp + "\"\n\n"
			}
		}
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": k, "mid/m.go": mid, "conv/c.go": conv, "app/a.go": src + tc.app + "\n"})
		_, err := Dir(filepath.Join(dir, "k"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1532")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.app, err, tc.bad)
		}
	}
}

// TestImporterEnds has an importer with a trusted function that gives memory to the library. The
// look at it translates the checked package again, for its methods, and that one must not look at
// the importer again: it had no end.
func TestImporterEnds(t *testing.T) {
	const text = "package k\n\nvar last string\n\n//lean:ensures true\nfunc Set(s string) { last = s }\n\n//lean:ensures true\nfunc Len() int { return len(last) }\n"
	const node = "package k\n\n//lean:heap\ntype Node struct {\n\tB []byte\n\tN int\n}\n\nvar top *Node\n\n//lean:ensures true\nfunc Set(p *Node) { top = p }\n\n//lean:ensures true\nfunc Has() bool { return top != nil }\n"
	const read = "//lean:trusted\nfunc read(r io.Reader, b []byte) { io.ReadFull(r, b) }\n"
	for _, tc := range []struct {
		k, app string
		bad    bool
	}{
		{text, "import (\n\t\"io\"\n\n\t\"m/k\"\n)\n\nfunc H(b []byte) { k.Set(string(b)) }\n\n", false},
		{text, "import (\n\t\"io\"\n\t\"unsafe\"\n\n\t\"m/k\"\n)\n\nfunc H(b []byte) { k.Set(unsafe.String(&b[0], len(b))) }\n\n", true},
		{node, "import (\n\t\"io\"\n\n\t\"m/k\"\n)\n\nfunc H() { k.Set(&k.Node{N: 1}) }\n\n", false},
		{node, "import (\n\t\"io\"\n\n\t\"m/k\"\n)\n\nfunc H(b []byte) { k.Set(&k.Node{B: b}) }\n\n", true},
	} {
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": tc.k, "app/a.go": "package app\n\n" + tc.app + read,
			"top/t.go": "package top\n\nimport (\n\t\"io\"\n\n\t\"m/app\"\n)\n\nvar _ = app.H\n\n" + read})
		_, err := Dir(filepath.Join(dir, "k"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1532")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.app, err, tc.bad)
		}
	}
}
