package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// The body of an HTTP request (issue #1544). net/http can read and close it after the function that
// sent the request returned: "RoundTrip … may do so in a separate goroutine". That is a write if the
// body is a reader that the caller can see too, or if it has a Read method of the program. A body that
// the function makes itself of its own bytes (bytes.NewReader(b)) is no problem.

// sendsBody has the functions of the library that take the body of a request, or a request.
var sendsBody = []string{"net/http.NewRequest", "net/http.NewRequestWithContext", "net/http.Post", "net/http.Client.Post", "net/http.Client.Do",
	"net/http.Transport.RoundTrip", "net/http.RoundTripper.RoundTrip"}

// runsLate is runsLater for a call in the body: a function that sends a request counts if the body can
// reach a reader that it did not make itself.
func (b *bodyFlow) runsLate(fn *types.Func) bool {
	if b.t.runsLater(fn) {
		return true
	}
	if fn == nil || !isSender(fn) && !(b.t.ofProgram(fn.Pkg()) && slices.ContainsFunc(allParams(fn.Type().(*types.Signature)), func(p *types.Var) bool { return isRequest(p.Type()) })) {
		return false // a function of the program that gets a request can send it
	}
	return b.reachesReader()
}

// isSender tells if fn is in sendsBody.
func isSender(fn *types.Func) bool {
	return fn.Pkg() != nil && slices.Contains(sendsBody, fn.Pkg().Path()+"."+funcKey(fn))
}

// hidesReader tells if ty is an interface of the library or a request: the use of a parameter of such
// a type does not say what the function does with the value in it.
func hidesReader(ty types.Type) bool {
	path, _, _ := sysNamed(ty)
	return types.IsInterface(ty) && isStdPath(path) && path != "" && path != "context" || isRequest(ty)
}

func isRequest(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "net/http" && name == "Request"
}

// reachesReader tells if a value in the body can have a reader of the caller, of a package-level
// variable or of a type of the program.
func (b *bodyFlow) reachesReader() bool {
	const yes, no = 1, 2
	if b.readers == 0 {
		b.readers = no
		t := b.t
		params := allParams(t.funcObj(b.fd).Type().(*types.Signature))
		ast.Inspect(b.fd.Body, func(n ast.Node) bool {
			e, ok := n.(ast.Expr)
			if !ok || b.readers == yes || t.info.Types[e].IsType() {
				return b.readers != yes
			}
			outside := false
			switch x := e.(type) {
			case *ast.Ident:
				v, ok := t.info.Uses[x].(*types.Var)
				outside = ok && (isGlobalVar(v) && t.ofProgram(v.Pkg()) || slices.Contains(params, v))
			case *ast.CallExpr:
				fn := t.callee(x)
				outside = fn == nil && !t.info.Types[x.Fun].IsBuiltin() && !t.info.Types[x.Fun].IsType() || fn != nil && t.ofProgram(fn.Pkg())
			}
			if t.holdsReader(t.typeOf(e), outside) {
				b.readers = yes
			}
			return true
		})
	}
	return b.readers == yes
}

// holdsReader tells if a value of the type can have a reader with a Read method of the program in it.
// With outside the value comes from other code: then a reader of the library counts too, and an
// interface can have each type.
func (t *translator) holdsReader(ty types.Type, outside bool) bool {
	if ty == nil {
		return false
	}
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		ty = types.Unalias(ty)
		if seen[ty] || isError(ty) {
			return false
		}
		seen[ty] = true
		if path, _, ptr := sysNamed(ty); !ptr && path == "context" {
			return false
		} else if !ptr && path == "net/http" {
			return false // what the body of a request is made of counts, where the program makes it
		}
		if n, ok := ty.(*types.Named); ok && !types.IsInterface(ty) {
			o, _, _ := types.LookupFieldOrMethod(types.NewPointer(ty), true, t.pkg, "Read")
			m, ok := o.(*types.Func)
			if ok && t.ofProgram(m.Pkg()) || ok && outside {
				return true
			}
			if !t.ofProgram(n.Obj().Pkg()) {
				return false
			}
		}
		switch u := ty.Underlying().(type) {
		case *types.Interface, *types.TypeParam:
			return outside
		case *types.Pointer:
			return holds(u.Elem())
		case *types.Slice:
			return holds(u.Elem())
		case *types.Array:
			return holds(u.Elem())
		case *types.Chan:
			return holds(u.Elem())
		case *types.Map:
			return holds(u.Key()) || holds(u.Elem())
		case *types.Signature:
			return outside && holds(u.Results())
		case *types.Tuple:
			for v := range u.Variables() {
				if holds(v.Type()) {
					return true
				}
			}
		case *types.Struct:
			for f := range u.Fields() {
				if holds(f.Type()) {
					return true
				}
			}
		}
		return false
	}
	return holds(ty)
}

func (t *translator) ofProgram(p *types.Package) bool {
	return p == t.pkg || t.isDep(p)
}

// namesLate tells if the body has a function of the library that runs code later as a value
// (f := time.AfterFunc). go2lean does not follow it: each call can be a call of it.
func (b *bodyFlow) namesLate() bool {
	const yes, no = 1, 2
	if b.lateNames == 0 {
		b.lateNames = no
		ast.Inspect(b.fd.Body, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			fn, ok := b.t.info.Uses[id].(*types.Func)
			if !ok || b.t.ofProgram(fn.Pkg()) || !b.runsLate(fn) {
				return true
			}
			var e ast.Node = id
			if sel, ok := b.parent[id].(*ast.SelectorExpr); ok && sel.Sel == id {
				e = sel
			}
			for {
				p, ok := b.parent[e].(*ast.ParenExpr)
				if !ok {
					break
				}
				e = p
			}
			if c, ok := b.parent[e].(*ast.CallExpr); !ok || c.Fun != e {
				b.lateNames = yes
			}
			return true
		})
	}
	return b.lateNames == yes
}
