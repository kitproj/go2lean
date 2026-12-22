package diff

import (
	"go/token"
	"go/types"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestGoDepImports checks that the Go test imports only packages whose name
// is free in it: not the name of an import of the test, of another imported
// package, or of a declaration of the package under test. A file with such an
// import does not compile, so no function of the package could be tested.
func TestGoDepImports(t *testing.T) {
	testPkgMu.Lock()
	defer testPkgMu.Unlock()
	defer func(p *types.Package, d map[string]string) { testPkg, testDeps = p, d }(testPkg, testDeps)
	testPkg = types.NewPackage("example.com/p", "p")
	testPkg.Scope().Insert(types.NewFunc(token.NoPos, testPkg, "shape", types.NewSignatureType(nil, nil, nil, nil, nil, false)))
	testDeps = map[string]string{}
	var params []*types.Var
	for _, d := range []struct{ path, name string }{
		{"example.com/a/kind", "kind"}, {"example.com/b/kind", "kind"}, {"example.com/shape", "shape"}, {"example.com/bytes", "bytes"}, {"example.com/color", "color"},
	} {
		testDeps[d.path] = d.path
		pkg := types.NewPackage(d.path, d.name)
		n := types.NewNamed(types.NewTypeName(token.NoPos, pkg, "K", nil), types.Typ[types.Int], nil)
		params = append(params, types.NewVar(token.NoPos, testPkg, "", n))
	}
	fn := types.NewFunc(token.NoPos, testPkg, "F", types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), nil, false))
	want := `import kind "example.com/a/kind"
import color "example.com/color"

var _ kind.K

var _ color.K

`
	if got := goDepImports([]translate.Func{{Obj: fn}}); got != want {
		t.Errorf("got:\n%s\nwant:\n%s", got, want)
	}
}
