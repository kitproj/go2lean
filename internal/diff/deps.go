package diff

import (
	"fmt"
	"go/types"
	"sort"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// The types of other packages of the program (issue #146). A struct of the
// package under test can have a field whose type is a struct of another
// package, and a function a parameter or a result of a named type of one.
// The Lean side prints a value with GoShow, so each struct of another
// package that the values reach needs an instance too, under its Lean name
// (the namespace of its package, from the root). The Go side names the type
// as Go qualifies it (token.Kind), so the test imports the package.

// testDeps gives the Lean namespace of each other package of the program
// that the package under test uses, by import path. Set it with testPkg
// (setTestPkg), under testPkgMu.
var testDeps map[string]string

// setTestPkg sets testPkg and testDeps for the translation res.
func setTestPkg(res *translate.Result) {
	testPkg = res.Package
	testDeps = map[string]string{}
	for _, d := range res.Deps {
		testDeps[d.Path] = d.Namespace
	}
}

// depNamed gives the Lean name of n, a named type of another package of the
// program, or "" if it is not one.
func depNamed(n *types.Named) string {
	p := n.Obj().Pkg()
	if p == nil || p == testPkg || n.TypeArgs().Len() > 0 {
		return ""
	}
	ns, ok := testDeps[p.Path()]
	if !ok {
		return ""
	}
	return "_root_." + ns + "." + translate.LeanName(n.Obj().Name())
}

// leanShowInstances gives the GoShow instances of the structs of other
// packages that the structs and the functions of res reach, each after the
// ones of its fields, and then the ones of the structs of the package.
func leanShowInstances(res *translate.Result) string {
	var b strings.Builder
	seen := map[types.Type]bool{}
	var visit func(t types.Type)
	visit = func(t types.Type) {
		t = types.Unalias(t)
		if seen[t] {
			return
		}
		seen[t] = true
		switch u := t.(type) {
		case *types.Named:
			st, isStruct := u.Underlying().(*types.Struct)
			name := depNamed(u)
			if name == "" || !isStruct {
				visit(u.Underlying())
				return
			}
			for i := 0; i < st.NumFields(); i++ {
				visit(st.Field(i).Type())
			}
			if supported(u) {
				b.WriteString(leanShowInstanceAs(u.Obj(), name))
			}
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				visit(u.Field(i).Type())
			}
		case *types.Slice:
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Map:
			visit(u.Key())
			visit(u.Elem())
		case *types.Pointer:
			visit(u.Elem())
		}
	}
	for _, s := range res.Structs {
		visit(s.Type())
	}
	for _, fn := range res.Funcs {
		sig := fn.Obj.Type().(*types.Signature)
		if r := sig.Recv(); r != nil {
			visit(r.Type())
		}
		for i := 0; i < sig.Params().Len(); i++ {
			visit(sig.Params().At(i).Type())
		}
		for i := 0; i < sig.Results().Len(); i++ {
			visit(sig.Results().At(i).Type())
		}
	}
	for _, s := range res.Structs {
		if supported(s.Type()) {
			b.WriteString(leanShowInstance(s))
		}
	}
	return b.String()
}

// goTestImports are the names that the imports of the Go test files take:
// a package of the program with one of them is not imported (its values
// cannot be written).
var goTestImports = map[string]bool{"bufio": true, "bytes": true, "errors": true, "fmt": true, "math": true, "os": true, "exec": true, "strconv": true, "strings": true, "testing": true, "time": true}

// goDepImports gives the imports of the other packages of the program whose
// named types the parameters and the results of fns name, as Go qualifies
// them (by the name of the package), each with a use of one of its types,
// so that the import is used. A package whose name is taken in the test, by
// another of these packages or by a declaration of the package under test
// (which can import it by another name), is not imported.
func goDepImports(fns []translate.Func) string {
	found := map[string]*types.TypeName{}
	names := map[string]bool{} // the names of the packages of found
	seen := map[types.Type]bool{}
	var visit func(t types.Type)
	visit = func(t types.Type) {
		t = types.Unalias(t)
		if seen[t] {
			return
		}
		seen[t] = true
		switch u := t.(type) {
		case *types.Named:
			if p := u.Obj().Pkg(); p != nil && p != testPkg && testDeps[p.Path()] != "" && !goTestImports[p.Name()] && u.Obj().Exported() && u.TypeArgs().Len() == 0 {
				if found[p.Path()] == nil && !names[p.Name()] && testPkg.Scope().Lookup(p.Name()) == nil {
					names[p.Name()] = true
					found[p.Path()] = u.Obj()
				}
			}
			visit(u.Underlying())
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				visit(u.Field(i).Type())
			}
		case *types.Slice:
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Map:
			visit(u.Key())
			visit(u.Elem())
		case *types.Pointer:
			visit(u.Elem())
		}
	}
	for _, fn := range fns {
		sig := fn.Obj.Type().(*types.Signature)
		if r := sig.Recv(); r != nil {
			visit(r.Type())
		}
		for i := 0; i < sig.Params().Len(); i++ {
			visit(sig.Params().At(i).Type())
		}
		for i := 0; i < sig.Results().Len(); i++ {
			visit(sig.Results().At(i).Type())
		}
	}
	paths := make([]string, 0, len(found))
	for p := range found {
		paths = append(paths, p)
	}
	sort.Strings(paths)
	var b strings.Builder
	for _, p := range paths {
		fmt.Fprintf(&b, "import %s %q\n", found[p].Pkg().Name(), p)
	}
	for _, p := range paths {
		fmt.Fprintf(&b, "\nvar _ %s.%s\n", found[p].Pkg().Name(), found[p].Name())
	}
	if b.Len() > 0 {
		b.WriteString("\n")
	}
	return b.String()
}
