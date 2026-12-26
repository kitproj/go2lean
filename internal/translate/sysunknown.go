package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// Text that a concurrent program builds, as fmt.Sprintf and s + t.
//
// The model has a number for each string constant, and no other operation on a
// string than ==. A text that the program builds is one value, unknownText: a
// list with one element. A string constant, nil and the errors of context are
// integers, so no one of them is this value.
//
// A comparison looks for the unknown value in the model. If one side is it, the
// model takes each of the two answers (sf.choice): a proof is true for each text
// that Go can have there. The model can then have runs that Go does not have, so
// a search can give a false alarm, and never a false proof. What compares text
// with one answer is an error in a program that builds text: see textCheck, and
// the comparisons in //lean:always (stateExpr).
const unknownText = "(.snoc .nil (.lit 0))"

// sysTextFuncs are the library functions that give a text or an error that the
// model does not know, or a boolean about a text. They change nothing, do not
// wait and do not panic. "print" writes its arguments to the standard output,
// and is a statement.
var sysTextFuncs = map[string]string{
	"fmt.Sprintf": "text", "fmt.Sprint": "text", "fmt.Sprintln": "text",
	"fmt.Errorf": "text", "errors.New": "text",
	"fmt.Printf": "print", "fmt.Print": "print", "fmt.Println": "print",
	"strings.Join": "text", "strings.Replace": "text", "strings.ReplaceAll": "text",
	"strings.ToLower": "text", "strings.ToUpper": "text",
	"strings.Trim": "text", "strings.TrimLeft": "text", "strings.TrimRight": "text",
	"strings.TrimSpace": "text", "strings.TrimPrefix": "text", "strings.TrimSuffix": "text",
	"strings.HasPrefix": "bool", "strings.HasSuffix": "bool",
	"strings.Contains": "bool", "strings.EqualFold": "bool",
	"strconv.Itoa": "text", "strconv.Quote": "text", "strconv.FormatBool": "text",
	"path.Join": "text", "path.Base": "text", "path.Dir": "text", "path.Ext": "text", "path.Clean": "text",
	"path/filepath.Join": "text", "path/filepath.Base": "text", "path/filepath.Dir": "text",
	"path/filepath.Ext": "text", "path/filepath.Clean": "text",
}

// sysTextFunc gives what a call of a function of sysTextFuncs gives, or "".
func (t *translator) sysTextFunc(c *ast.CallExpr) string {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Type().(*types.Signature).Recv() != nil {
		return ""
	}
	return sysTextFuncs[fn.Pkg().Path()+"."+fn.Name()]
}

// sysBuildsText says that a function of the program builds a text, or asks for
// a boolean about one.
func (t *translator) sysBuildsText(order []*ast.FuncDecl) bool {
	found := false
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				if k := t.sysTextFunc(n); k != "" && k != "print" {
					found = true
				}
			case *ast.BinaryExpr:
				if tv := t.info.Types[n]; n.Op == token.ADD && tv.Value == nil && sysIsString(tv.Type) {
					found = true
				}
			}
			return !found
		})
	}
	return found
}

func sysIsString(ty types.Type) bool {
	if ty == nil {
		return false
	}
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// sysHasText says that a value of the type has a string or an error in it.
func sysHasText(ty types.Type) bool {
	if sysError(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsString != 0
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if sysHasText(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Array:
		return sysHasText(u.Elem())
	case *types.Slice:
		return sysHasText(u.Elem())
	case *types.Map:
		return sysHasText(u.Key()) || sysHasText(u.Elem())
	}
	return false
}

// textCheck rejects the maps with text in their keys, in a program that builds
// text: the model would compare the unknown text with each key, with one answer.
func (sf *sysFunc) textCheck() {
	seen := map[types.Type]bool{}
	ast.Inspect(sf.fd.Body, func(n ast.Node) bool {
		if _, lit := n.(*ast.FuncLit); lit {
			return false // a function of its own
		}
		e, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		ty := sf.t.info.TypeOf(e)
		if ty == nil || seen[ty] {
			return true
		}
		seen[ty] = true
		if m, ok := ty.Underlying().(*types.Map); ok && sysHasText(m.Key()) {
			sf.errorf(e, "a map with strings as keys, in a program that builds a string or an error (fmt.Sprintf, s + t): the model does not know the text")
		}
		return true
	})
}

// choice gives a boolean that is each of the two: the model takes both ways.
// Channel 0 is closed (see compile), so the two receives are always ready.
func (sf *sysFunc) choice(at ast.Node) string {
	dst, v, ok := sf.tmp(), sf.tmp(), sf.tmp()
	yes, end := sf.newLabel(), sf.newLabel()
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 0)", dst))
	sf.fixups = append(sf.fixups, fixup{at: sf.emit(at, ""), render: func(target func(int) int) string {
		recv := fmt.Sprintf(".recv (.lit 0) %d %d", v, ok)
		return fmt.Sprintf(".select [%s %d, %s %d] none", recv, target(yes), recv, target(end))
	}})
	sf.setLabel(yes)
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 1)", dst))
	sf.setLabel(end)
	return fmt.Sprintf("(.var %d)", dst)
}

// textEq gives x == y for two strings or two errors. withNil says that one of
// them is the constant nil, which no built error is.
func (sf *sysFunc) textEq(x, y string, withNil bool, at ast.Node) string {
	eq := "(.eq " + x + " " + y + ")"
	if !sf.t.sysText || withNil {
		return eq
	}
	dst, end := sf.tmp(), sf.newLabel()
	sf.emit(at, fmt.Sprintf(".assign %d %s", dst, eq))
	// The length of a number is 0, and the one of the unknown text is 1.
	sf.jz(at, "(.add (.len "+x+") (.len "+y+"))", end)
	sf.emit(at, fmt.Sprintf(".assign %d %s", dst, sf.choice(at)))
	sf.setLabel(end)
	return fmt.Sprintf("(.var %d)", dst)
}

// textCall translates a call of a function of sysTextFuncs.
func (sf *sysFunc) textCall(c *ast.CallExpr) (string, bool) {
	kind := sf.t.sysTextFunc(c)
	if kind == "" {
		return "", false
	}
	if c.Ellipsis.IsValid() {
		sf.errorf(c, "a call of "+sf.t.callee(c).FullName()+" with a slice of arguments (args...)")
		return "(.lit 0)", true
	}
	isFmt := sf.t.callee(c).Pkg().Path() == "fmt"
	for _, a := range c.Args {
		tv := sf.t.info.Types[a]
		if tv.Value != nil || tv.IsNil() {
			continue
		}
		if isFmt && !fmtPlain(tv.Type) {
			sf.errorf(a, "an argument of the type "+types.TypeString(tv.Type, types.RelativeTo(sf.t.pkg))+" of a function of fmt (only integers, booleans, strings, errors, and arrays, slices, maps and structs of these, with no methods)")
			continue
		}
		// The value is not in the model. A read of shared memory, a call and
		// an index that can be out of range in it are.
		sf.expr(a)
	}
	if kind == "bool" {
		return sf.choice(c), true
	}
	return unknownText, true
}

// fmtPlain says that fmt prints a value of the type with no call of a method of
// the program, and that the model has the value.
func fmtPlain(ty types.Type) bool {
	ty = types.Unalias(ty)
	if sysError(ty) {
		return true // the errors of context, and built ones
	}
	if n, ok := ty.(*types.Named); ok && n.NumMethods() > 0 {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if u.Field(i).Embedded() || !fmtPlain(u.Field(i).Type()) {
				return false
			}
		}
		return true
	case *types.Array:
		return fmtPlain(u.Elem())
	case *types.Slice:
		return fmtPlain(u.Elem())
	case *types.Map:
		return fmtPlain(u.Key()) && fmtPlain(u.Elem())
	}
	return false
}
