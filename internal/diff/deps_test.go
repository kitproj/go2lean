package diff

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// lockTestPkg sets testPkg and testDeps for a test.
func lockTestPkg(t *testing.T, pkg *types.Package, deps map[string]string) {
	t.Helper()
	testPkgMu.Lock()
	p, d, i := testPkg, testDeps, testImports
	testPkg, testDeps, testImports = pkg, deps, nil
	t.Cleanup(func() {
		testPkg, testDeps, testImports = p, d, i
		testPkgMu.Unlock()
	})
}

// TestGoDepImports checks the names of the packages in the Go test: those of
// its own imports, and an alias for each other package, whose name can be
// taken in the test. A package that the test does not name is not imported:
// Go rejects it.
func TestGoDepImports(t *testing.T) {
	lockTestPkg(t, types.NewPackage("example.com/p", "p"), nil)
	named := func(path, name string) types.Type {
		pkg := types.NewPackage(path, name)
		if path == testPkg.Path() {
			pkg = testPkg
		}
		return types.NewNamed(types.NewTypeName(token.NoPos, pkg, "K", nil), types.Typ[types.Int], nil)
	}
	body := ""
	for _, c := range []struct{ path, name, want string }{
		{"example.com/p", "p", "K"},
		{"time", "time", "time.K"},
		{"example.com/a/kind", "kind", "go2leanDep0.K"},
		{"example.com/b/kind", "kind", "go2leanDep1.K"},
		{"example.com/time", "time", "go2leanDep2.K"},
		{"example.com/len", "len", "go2leanDep3.K"},
		{"example.com/a/kind", "kind", "go2leanDep0.K"},
	} {
		got := types.TypeString(named(c.path, c.name), qualifier)
		if got != c.want {
			t.Errorf("%s: %s, want %s", c.path, got, c.want)
		}
		if c.name != "len" {
			body += got + "\n"
		}
	}
	want := "import go2leanDep0 \"example.com/a/kind\"\nimport go2leanDep1 \"example.com/b/kind\"\nimport go2leanDep2 \"example.com/time\"\n\n"
	if got := goDepImports(body); got != want {
		t.Errorf("got:\n%s\nwant:\n%s", got, want)
	}
}

// importMap imports the packages of a test.
type importMap map[string]*types.Package

func (m importMap) Import(path string) (*types.Package, error) { return m[path], nil }

// TestLiteralFiles checks a literal of refute in a package whose files import
// two packages of one name: the names are those of the file of the function,
// or else of a file in which the literal has the type of the parameter, and
// the error is about the literal, not about the import.
func TestLiteralFiles(t *testing.T) {
	fset := token.NewFileSet()
	m := importMap{}
	check := func(path string, srcs ...string) *types.Package {
		var files []*ast.File
		for _, src := range srcs {
			f, err := parser.ParseFile(fset, path+".go", src, 0)
			if err != nil {
				t.Fatal(err)
			}
			files = append(files, f)
		}
		pkg, err := (&types.Config{Importer: m}).Check(path, fset, files, nil)
		if err != nil {
			t.Fatal(err)
		}
		m[path] = pkg
		return pkg
	}
	check("a/kind", "package kind\ntype K int\ntype S struct{ N int }\nconst Two K = 2\nconst U = 2")
	check("b/kind", "package kind\ntype K int\ntype S struct{ N, M int }\nconst Two K = 3\nconst U = 3")
	pkg := check("p", "package p\nimport \"a/kind\"\nfunc FA(k kind.K, s kind.S) {}",
		"package p\nimport \"b/kind\"\nfunc FB(k kind.K, s kind.S) {}",
		"package p\nimport ak \"a/kind\"\nfunc FC(k ak.K, s ak.S, n int) {}")
	lockTestPkg(t, pkg, map[string]string{"a/kind": "a.kind", "b/kind": "b.kind"})
	for _, c := range []struct {
		fn         string
		param      int
		lit        string
		want, fail string
	}{
		{"FA", 0, "kind.Two", "(2 : Int64)", ""},
		{"FB", 0, "kind.Two", "(3 : Int64)", ""},
		{"FA", 0, "kind.U", "(2 : Int64)", ""},
		{"FB", 0, "kind.U", "(3 : Int64)", ""},
		{"FB", 1, "kind.S{M: 4}", "({ N := (0 : Int64), M := (4 : Int64) } : _root_.b.kind.S)", ""},
		{"FC", 0, "ak.Two", "(2 : Int64)", ""},
		{"FC", 0, "kind.K(5)", "(5 : Int64)", ""},
		{"FC", 2, "7", "(7 : Int64)", ""},
		{"FA", 1, "kind.S{M: 4}", "", "unknown field M in struct literal"},
		{"FA", 1, "kind.S{Q: 1}", "", "unknown field Q in struct literal"},
		{"FC", 1, "kind.S{Q: 1}", "", "unknown field Q in struct literal"},
		{"FA", 0, "nope.K(1)", "", "undefined: nope"},
	} {
		fn := pkg.Scope().Lookup(c.fn)
		p := fn.Type().(*types.Signature).Params().At(c.param)
		v, err := (&litConv{at: fn.Pos()}).read(pkg, c.lit, p.Type())
		if c.fail != "" {
			if err == nil || !strings.Contains(err.Error(), c.fail) {
				t.Errorf("%s %s: error %v, want %q", c.fn, c.lit, err, c.fail)
			}
			continue
		}
		if err != nil || v.leanLit != c.want {
			t.Errorf("%s %s = %s, %v, want %s", c.fn, c.lit, v.leanLit, err, c.want)
		}
	}
}
