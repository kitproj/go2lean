package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Code of the program that net/http calls for a request (issues #1681 and #1686). The dial function of
// an http.Transport runs in a goroutine that goes on after a timeout, and the RoundTrip of a type of the
// program can start one. So a function or a value of the program in a field of one of these types counts
// as code that can run after the trusted function returned.

// hookTypes are the types of the library with fields for such code.
var hookTypes = []string{"net/http.Client", "net/http.Transport", "net/http/httptrace.ClientTrace", "net.Dialer", "net.Resolver", "net.ListenConfig", "crypto/tls.Config"}

func isHookType(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return slices.Contains(hookTypes, path+"."+name)
}

// findHooks adds the values that n puts in a field of a hookTypes type to the late code.
func (b *bodyFlow) findHooks(n ast.Node) {
	switch n := n.(type) {
	case *ast.CompositeLit:
		if ty := b.t.typeOf(n); ty != nil && isHookType(ty) {
			for _, el := range n.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					el = kv.Value
				}
				b.hook(ty, el)
			}
		}
	case *ast.AssignStmt:
		for i, l := range n.Lhs {
			sel, ok := ast.Unparen(l).(*ast.SelectorExpr)
			if !ok || b.t.typeOf(sel.X) == nil || !isHookType(b.t.typeOf(sel.X)) {
				continue
			}
			if len(n.Lhs) == len(n.Rhs) {
				b.hook(b.t.typeOf(sel.X), n.Rhs[i])
			} else {
				b.hook(b.t.typeOf(sel.X), n.Rhs[0])
			}
		}
	}
}

// hook adds the value e of a field of owner to the late code, if it has code of the program that can run
// later. An http.Client calls its Transport, its Jar and its CheckRedirect before it returns, so these
// count only if they have late code themselves.
func (b *bodyFlow) hook(owner types.Type, e ast.Expr) {
	t := b.t
	_, name, _ := sysNamed(owner)
	client := name == "Client"
	ty := t.typeOf(e)
	if ty == nil || isNil(t.info, e) || !holdsCode(ty) && !t.holdsInterface(ty) && !t.holdsProgramType(ty) {
		return
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		if client {
			return
		}
		// Its writes are late. It is no reason to take another function for late.
		b.late = append(b.late, lateCode{from: e.Pos(), to: e.End(), own: true})
		return
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND && isHookType(t.typeOf(lit)) {
			return // its own fields count
		}
	case *ast.SelectorExpr, *ast.CallExpr:
		// http.DefaultTransport, http.ProxyFromEnvironment and (&net.Dialer{}).DialContext
		fun := ast.Expr(x.(ast.Expr))
		if c, ok := x.(*ast.CallExpr); ok {
			fun = c.Fun
		}
		if sel, ok := ast.Unparen(fun).(*ast.SelectorExpr); ok {
			if o := t.info.Uses[sel.Sel]; o != nil && o.Pkg() != nil && !t.ofProgram(o.Pkg()) {
				return
			}
		}
	}
	if client && !t.lateValue(ty) {
		return
	}
	b.late = append(b.late, lateCode{from: e.Pos(), to: e.End()})
	b.hooks = true
}

// lateValue tells if a method of a value of the type can have late code. While findLateFuncs looks for
// these, each value of the program can.
func (t *translator) lateValue(ty types.Type) (late bool) {
	if t.lateFuncs == nil {
		t.findLateFuncs()
	}
	if t.findingLate {
		return true
	}
	t.dynMethods(ty, func(m *types.Func) { late = late || t.runsLateFunc(m) })
	if t.holdsInterface(ty) {
		for _, name := range []string{"RoundTrip", "Cookies", "SetCookies"} {
			late = late || slices.ContainsFunc(t.namedMethods(name), t.runsLateFunc)
		}
	}
	return late
}

// holdsProgramType tells if the type has a type of the program with methods in it.
func (t *translator) holdsProgramType(ty types.Type) (holds bool) {
	typesIn(ty, func(ty types.Type) {
		if n, ok := ty.(*types.Named); ok && t.ofProgram(n.Obj().Pkg()) {
			holds = true
		}
	})
	return holds
}

// runsHook tells if the call of the function fn with the client, the transport or the like as its
// receiver can run code of the program later: the body puts some in one, or it gets one from a function
// of the program.
func (b *bodyFlow) runsHook(c *ast.CallExpr, fn *types.Func, e ast.Expr) bool {
	recv := typeOfRecv(fn)
	path, name, _ := sysNamed(recv)
	tripper := path == "net/http" && name == "RoundTripper"
	if !isHookType(recv) && !tripper {
		return false
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || ast.Unparen(sel.X) != ast.Unparen(e) {
		return false
	}
	if b.hooks || tripper { // no RoundTripper of the library has the memory of e
		return true
	}
	found := false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok {
			fn := b.t.callee(c)
			found = found || fn != nil && b.t.ofProgram(fn.Pkg()) && b.t.holdsHook(b.t.typeOf(c))
		}
		return !found
	})
	return found
}

// holdsHook tells if the type has one of hookTypes or an http.RoundTripper in it.
func (t *translator) holdsHook(ty types.Type) (holds bool) {
	typesIn(ty, func(ty types.Type) {
		path, name, _ := sysNamed(ty)
		holds = holds || isHookType(ty) || path == "net/http" && name == "RoundTripper"
	})
	return holds
}

// inHook tells if v is a variable of a function literal that hook found, and only the library can have
// its memory outside of the literal: the library gives the parameters, and gets the results. The
// literal must not send v on a channel, and must not give it to other code of the program. An
// assignment of v to a variable from outside is a late write of that variable.
func (b *bodyFlow) inHook(v *types.Var) bool {
	i := slices.IndexFunc(b.late, func(l lateCode) bool { return l.own && !l.store && l.from <= v.Pos() && v.Pos() < l.to })
	if i < 0 {
		return false
	}
	for _, id := range b.uses[v] {
		for n := ast.Node(id); n != nil && n.Pos() >= b.late[i].from && n.End() <= b.late[i].to; n = b.parent[n] {
			switch n := n.(type) {
			case *ast.SendStmt, *ast.GoStmt:
				return false
			case *ast.CallExpr:
				if fn := b.t.callee(n); !b.t.info.Types[n.Fun].IsType() && !b.t.info.Types[n.Fun].IsBuiltin() && (fn == nil || b.t.ofProgram(fn.Pkg())) {
					return false
				}
			}
		}
	}
	return true
}
