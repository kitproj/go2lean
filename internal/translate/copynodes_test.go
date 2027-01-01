package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestCopyNodes checks the copy of the nodes of another package (issue #1850). Run with
// -update to write the expected files.
func TestCopyNodes(t *testing.T) {
	for _, pkg := range []string{"q", "p", "r", "two", "both"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "copynodes", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestCopyNodesReject has what the copy cannot have: then the node is an error, with the
// reason.
func TestCopyNodesReject(t *testing.T) {
	t.Parallel()
	const node = `//lean:heap
type Node struct {
	V    int
	Next *Node
}
`
	// The function F of the importer uses the node, if use has no other code.
	const use = "//lean:may_panic\nfunc F(v int) int { return lib.New(v).Get() }\n"
	tests := map[string]struct{ lib, use, want string }{
		"ok":       {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }"},
		"a struct": {lib: node + "\ntype Box struct{ n *Node }\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", want: "its type Box has the node Node in it"},
		"reflect": {lib: "import \"reflect\"\n\n" + node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return reflect.TypeOf(n).NumMethod() }",
			want: "the function Get uses reflect"},
		"a variable": {lib: node + "\nvar count int\n\nfunc New(v int) *Node { count++; return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", want: "the function New uses count"},
		"a constant": {lib: node + "\nconst one = 1\n\nfunc New(v int) *Node { return &Node{V: v + one} }\n\nfunc (n *Node) Get() int { return n.V }", want: "the function New uses one"},
		"another function": {lib: node + "\nfunc inc(v int) int { return v + 1 }\n\nfunc New(v int) *Node { return &Node{V: inc(v)} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "the function New uses the function inc, which has no node"},
		"another type": {lib: "//lean:heap\ntype Node struct{ P Pair }\n\ntype Pair struct{ a int }\n\nfunc New(v int) *Node { return &Node{P: Pair{v}} }\n\nfunc (n *Node) Get() int { return n.P.a }",
			want: "the type Node uses the type Pair, which is not //lean:heap"},
		"a method that nothing calls": {lib: node + "\nvar count int\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }\n\nfunc (n *Node) Count() int { return count }",
			want: "the function Count uses count"},
		"a trusted function": {lib: node + "\n//lean:trusted\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", want: "it has a //lean:trusted"},
		"a name of its package in a contract": {lib: node + "\n//lean:requires v != New(v).V\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "a contract has the name New"},
		"a name of the importer in a contract": {lib: node + "\n//lean:requires len(s) > 0\nfunc New2(s []int) *Node { return &Node{V: s[0]} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "func len(s []int) int { return 1 }\n\n//lean:may_panic\nfunc F(s []int) int { return lib.New2(s).Get() }",
			want: "a contract has the name len"},
		"a name of the importer in the code": {lib: node + "\nfunc New2(s []int) *Node { return &Node{V: len(s)} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "func len(s []int) int { return 1 }\n\n//lean:may_panic\nfunc F(s []int) int { return lib.New2(s).Get() }",
			want: "len in line 9 means something else with the copy"},
		"a name that the importer has": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", use: use + "\nfunc lib_New() {}",
			want: "does not type-check: line"},
		"a local name that hides the copy": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "//lean:may_panic\nfunc F(v int) int {\n\tlib_New := func(v int) *lib.Node { return nil }\n\tif v > 3 {\n\t\treturn lib_New(v).Get()\n\t}\n\treturn lib.New(v).Get()\n}",
			want: "lib_New in line 11 means something else with the copy"},
		"an embedded node": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "type T struct{ *lib.Node }\n\n//lean:may_panic\nfunc F(v int) int { return T{lib.New(v)}.Get() }",
			want: "a struct embeds the node Node"},
		"a variable with a node": {lib: node + "\nvar top *Node\n\nfunc Put(n *Node) { top = n }\n\nfunc Bump() { top.V = 7 }\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "its package-level variable top can have a node in it"},
		"a variable that hides a node": {lib: node + "\nvar top any\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "its package-level variable top can have a node in it"},
		"a node that is an error": {lib: node + "\nvar last error\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }\n\nfunc (n *Node) Error() string { return \"\" }",
			want: "the node Node has an Error method"},
		"a variable of the importer": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "var top struct{ n []*lib.Node }\n\n" + use, want: "the package-level variable top can have a node in it"},
		"a conversion": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "type plain struct {\n\tV    int\n\tNext *lib.Node\n}\n\nfunc G(p *plain) *lib.Node { return (*lib.Node)(p) }\n\n" + use, want: "line 10 converts a pointer to a node"},
		"a conversion in the package": {lib: node + "\ntype plain struct {\n\tV    int\n\tNext *Node\n}\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return (*Node)(n).V }",
			want: "its type plain has the node Node in it"},
		"a conversion in a copy": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return (*Node)(n).V }",
			want: "converts a pointer to a node"},
		"a Go version": {lib: "//go:build go1.21\n\npackage lib\n\n" + node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "a file of it has a Go version of its own"},
	}
	for name, test := range tests {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if test.use == "" {
				test.use = use
			}
			if !strings.Contains(test.lib, "package lib") {
				test.lib = "package lib\n\n" + test.lib
			}
			dir := t.TempDir()
			for file, text := range map[string]string{
				"go.mod":     "module m\n\ngo 1.24\n",
				"lib/lib.go": test.lib,
				"use/use.go": "package use\n\nimport \"m/lib\"\n\n" + test.use,
			} {
				if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, file)), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			_, err := Dir(filepath.Join(dir, "use"), Options{})
			if test.want == "" {
				if err != nil {
					t.Error(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), "go2lean cannot copy the nodes of m/lib into this package: ") || !strings.Contains(err.Error(), test.want) {
				t.Errorf("want %q, got %v", test.want, err)
			}
		})
	}
}
