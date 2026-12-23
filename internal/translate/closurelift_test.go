package translate

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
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

// TestLiftDump writes the lifted text of the files that LIFT_IN matches to
// the directory LIFT_OUT, to compare the two programs in Go.
func TestLiftDump(t *testing.T) {
	in, out := os.Getenv("LIFT_IN"), os.Getenv("LIFT_OUT")
	if in == "" {
		t.Skip("LIFT_IN is not set")
	}
	files, err := filepath.Glob(in)
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range files {
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		if s := liftSource(t, filepath.Base(f), src); s != "" {
			if err := os.WriteFile(filepath.Join(out, filepath.Base(f)), []byte(s), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
}
