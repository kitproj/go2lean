package translate

import (
	"go/importer"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// TestPureStdFuncs checks the list of functions of the standard library that
// a pure String or Error method can call (fmtpure.go, issue #769): each
// exists, and takes only strings, numbers, bools and runes, so that it
// cannot write memory of the caller, call a function value or call a method
// of an argument. The functions of pureStdReads take a slice too, which
// they only read.
func TestPureStdFuncs(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	pkgs := map[string]*types.Package{}
	for key := range pureStdFuncs {
		i := strings.LastIndex(key, ".")
		path, name := key[:i], key[i+1:]
		p := pkgs[path]
		if p == nil {
			var err error
			if p, err = imp.Import(path); err != nil {
				t.Fatal(err)
			}
			pkgs[path] = p
		}
		fn, ok := p.Scope().Lookup(name).(*types.Func)
		if !ok {
			t.Errorf("%s is not a function", key)
			continue
		}
		sig := fn.Type().(*types.Signature)
		for i := 0; i < sig.Params().Len(); i++ {
			b, ok := sig.Params().At(i).Type().Underlying().(*types.Basic)
			if ok && b.Kind() != types.UnsafePointer {
				continue
			}
			if !pureStdReads[key] {
				t.Errorf("%s takes %s, which is not a basic type, and is not in pureStdReads", key, sig.Params().At(i).Type())
			}
		}
	}
	for key := range pureStdReads {
		if !pureStdFuncs[key] {
			t.Errorf("%s is in pureStdReads but not in pureStdFuncs", key)
		}
	}
	for _, key := range []string{"errors.Is", "errors.As", "errors.Unwrap", "unicode/utf8.EncodeRune", "unicode/utf8.AppendRune",
		"strconv.AppendInt", "strings.Map", "strings.FieldsFunc", "strings.IndexFunc", "strings.TrimFunc", "unicode.Is"} {
		if pureStdFuncs[key] {
			t.Errorf("%s is in pureStdFuncs: it writes memory of the caller or calls code of an argument (issue #769)", key)
		}
	}
}
