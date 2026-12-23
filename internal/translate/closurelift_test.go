package translate

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// liftSource gives the text of a file after liftClosures, or "" if it lifts
// nothing.
func liftSource(t *testing.T, name string, src []byte) string {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, name, src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
		Scopes: map[ast.Node]*types.Scope{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, Instances: map[*ast.Ident]types.Instance{}, Implicits: map[ast.Node]types.Object{}}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil)}
	pkg, err := conf.Check("p", fset, []*ast.File{f}, info)
	if err != nil {
		t.Fatal(err)
	}
	l := liftClosures(fset, pkg, info, []*ast.File{f}, map[string][]byte{name: src})
	if l == nil {
		return ""
	}
	pkg, err = conf.Check("p", fset, l.files, nil)
	if err != nil {
		t.Fatalf("the lifted file does not type-check: %v", err)
	}
	if !sameLifted(pkg, l.funcs) {
		t.Fatalf("the types changed:\n%s", l.srcs[name])
	}
	return string(l.srcs[name])
}

// The rewrite of liftClosures is in the trust base, so this test runs each
// program of testdata/liftrun/programs.go and its rewritten text in Go, on the same
// inputs: the results, the panics and the memory of the slice argument are the
// same.
func TestLiftedProgramsRun(t *testing.T) {
	t.Parallel()
	src, err := os.ReadFile(filepath.Join("testdata", "liftrun", "programs.go"))
	if err != nil {
		t.Fatal(err)
	}
	lifted := liftSource(t, "programs.go", src)
	fn := regexp.MustCompile(`(?m)^func (C\d+)\(`)
	made := regexp.MustCompile(`(?m)^func (?:\(.*\) )?(C\d+)_\w+[\[(]`)
	rewritten := map[string]bool{}
	for _, m := range made.FindAllStringSubmatch(lifted, -1) {
		rewritten[m[1]] = true
	}
	var kept []string
	var tables strings.Builder
	for _, pkg := range []string{"p", "q"} {
		fmt.Fprintf(&tables, "var %sFuncs = map[string]fn{\n", pkg)
		for _, m := range fn.FindAllStringSubmatch(string(src), -1) {
			fmt.Fprintf(&tables, "\t%q: %s.%s,\n", m[1], pkg, m[1])
			if pkg == "p" && !rewritten[m[1]] {
				kept = append(kept, m[1])
			}
		}
		tables.WriteString("}\n")
	}
	// Those keep the literal: a hidden name, a literal that is stored, passed
	// or deferred, and so on.
	if want := "C03 C23 C44 C45 C47 C48 C51"; strings.Join(kept, " ") != want {
		t.Errorf("the programs that keep all their literals: %s, want %s", strings.Join(kept, " "), want)
	}
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod":  "module lifted\n\ngo 1.24\n",
		"p/p.go":  string(src),
		"q/q.go":  strings.Replace(lifted, "\npackage p\n", "\npackage q\n", 1),
		"main.go": liftRunMain + tables.String(),
	} {
		if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, name)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil || string(out) != "" {
		t.Errorf("the programs differ: %v\n%s", err, out)
	}
}

// liftRunMain prints the calls where a function of p and of q differ.
const liftRunMain = `package main

import (
	"fmt"
	"lifted/p"
	"lifted/q"
)

type fn = func(int, int, []int) (int, []int)

func run(f fn, a, b int, s []int) (out string) {
	s = append(make([]int, 0, len(s)+3), s...)
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprint("panic ", r)
		}
		out += fmt.Sprint(" s=", s, s[:cap(s)])
	}()
	x, y := f(a, b, s)
	return fmt.Sprint(x, y, y == nil)
}

func main() {
	for name, f := range pFuncs {
		for _, a := range []int{0, 1, -3, 4, 7, 19} {
			for _, b := range []int{0, 2, -1, 5} {
				for _, s := range [][]int{nil, {1}, {3, -2}, {5, 1, 4}, {2, 2, 7, -9, 1}} {
					if x, y := run(f, a, b, s), run(qFuncs[name], a, b, s); x != y {
						fmt.Println(name, a, b, s, "\n ", x, "\n ", y)
					}
				}
			}
		}
	}
}

`
