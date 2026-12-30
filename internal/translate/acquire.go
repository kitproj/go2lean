package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Functions that acquire, and what their callers keep (issues #1183 and #1556).
//
// After a Lock, a Load of an atomic or a receive from a channel, a goroutine sees what another
// one wrote before its Unlock, Store or send. That is no data race, so memory that a function
// can reach can change in such a call. For s.mu.Lock() go2lean takes the mutex to guard *s, and
// makes *s new. It does not know what another mutex guards, or what the other side of a channel
// writes: lockGuard rejects a Lock of such a mutex in a function that can reach shared memory.
// The same holds for the callers of the function with the Lock. So acquires finds each function
// that can acquire something like that, itself or in a function that it calls, and
// checkAcquires rejects a call of one in a function that can reach shared memory.
//
// In a //lean:trusted function, and in a function that only such a function calls, a channel, a
// sync.WaitGroup, a sync.Once and a sync.Cond count too. What the body makes itself does not:
// then the other goroutine is its own.
//
// Not seen: a function of the library or of another module that waits for a goroutine of the
// program, other than those of the packages sync, sync/atomic and errgroup.

// checkAcquires rejects the uses of functions that acquire in the function, if it has a
// parameter that can reach shared memory.
func (f *funcCtx) checkAcquires() {
	t := f.t
	var param *types.Var
	for _, p := range allParams(f.sig) {
		if reachesData(p.Type()) {
			param = p
			break
		}
	}
	if param == nil || f.fd.Body == nil {
		return
	}
	self := t.funcObj(f.fd)
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, fn := range t.calledBy(n) {
			if fn != self && t.acquires(fn) {
				what := "a use of the function " + fn.Name() + ", which can acquire a mutex or an atomic, or wait for another goroutine"
				t.unsupportedFix(n, what,
					what+", in a function with the parameter "+param.Name()+", which can reach shared memory: another goroutine can change that memory during the call, with no data race, and the model of the call keeps it (issue #1556)",
					"Put the mutex or the atomic in the struct that it guards, or read the shared memory in a function that does not make this call.")
				return false
			}
		}
		return true
	})
}

// calledBy gives the functions of the program that the node n names, or that the library calls
// for it: Less in sort.Sort(x).
func (t *translator) calledBy(n ast.Node) []*types.Func {
	switch n := n.(type) {
	case *ast.CallExpr:
		return t.argMethods(n)
	case *ast.Ident:
		fn, ok := t.info.Uses[n].(*types.Func)
		if !ok {
			return nil
		}
		if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
			return t.namedMethods(fn.Name())
		}
		if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
			return []*types.Func{fn.Origin()}
		}
	}
	return nil
}

// acquires tells if the function fn of the program can acquire something and go2lean does not
// know which memory that makes visible.
func (t *translator) acquires(fn *types.Func) bool {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		facts := t.depFactsOf(fn.Pkg()).acquires
		does, known := facts[funcKey(fn)]
		return does || !known
	}
	if t.acquiring == nil {
		t.acquiring = map[*types.Func]bool{}
		calls := map[*types.Func][]*types.Func{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return // assembly: see docs/trust.md
			}
			t.acquiring[fn] = t.acquiresHere(fd)
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				for _, g := range t.calledBy(n) {
					if g.Pkg() == t.pkg {
						calls[fn] = append(calls[fn], g)
					} else if t.acquires(g) {
						t.acquiring[fn] = true
					}
				}
				return true
			})
		})
		for changed := true; changed; {
			changed = false
			for fn, gs := range calls {
				if !t.acquiring[fn] && slices.ContainsFunc(gs, func(g *types.Func) bool { return t.acquiring[g] }) {
					t.acquiring[fn], changed = true, true
				}
			}
		}
	}
	return t.acquiring[fn]
}

// acquiresHere is acquires for the body of fd itself.
func (t *translator) acquiresHere(fd *ast.FuncDecl) (found bool) {
	b := t.newBodyFlow(fd)
	b.fresh = map[*types.Var]uint8{}
	trusted := docHas(fd.Doc, "//lean:trusted")
	params := allParams(t.funcObj(fd).Type().(*types.Signature))
	// foreign tells if other code can have the mutex, the channel or the like that e is.
	foreign := func(e ast.Expr, guards bool) bool {
		v := rootOf(t.info, e)
		switch {
		case v == nil || isGlobalVar(v):
			return true
		case slices.Contains(params, v):
			if place, _ := t.guardedStruct(e); guards && place != nil {
				return false // the struct is new after the call: see callUse
			}
			return trusted || ast.Unparen(e) != ast.Expr(identOf(ast.Unparen(e)))
		}
		return !b.isFresh(v) && !isChan(v.Type())
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		if !ok || found {
			return !found
		}
		if c, ok := e.(*ast.CallExpr); ok {
			if _, unknown := t.acquireHavoc(c); unknown && !trusted {
				found = true
			}
			if m, guards := t.acquired(c); m != nil && foreign(m, guards) {
				found = found || trusted || !guards
			}
		}
		if tv := t.info.Types[e]; tv.IsValue() && isChan(tv.Type) {
			switch x := e.(type) {
			case *ast.CallExpr:
				fn := t.callee(x)
				own := isBuiltinCall(t.info, x, "make") || t.info.Types[x.Fun].IsType() ||
					fn != nil && fn.Pkg() != nil && (fn.Pkg().Path() == "time" || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()))
				found = found || !own
			case *ast.ParenExpr:
			case *ast.SelectorExpr:
				if path, _, _ := sysNamed(t.typeOf(x.X)); path != "time" { // the C of a time.Timer
					found = found || foreign(e, false)
				}
			default:
				found = found || foreign(e, false)
			}
		}
		return true
	})
	return found
}

// rootOf gives the variable that the place e starts from, or nil.
func rootOf(info *types.Info, e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := info.ObjectOf(x).(*types.Var)
			return v
		case *ast.SelectorExpr:
			if info.Selections[x] == nil {
				v, _ := info.Uses[x.Sel].(*types.Var)
				return v
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}

// acquired gives the mutex, the atomic or the like that the call c of a function of the library
// acquires, or nil. guards tells if go2lean takes it to guard the struct that holds it.
func (t *translator) acquired(c *ast.CallExpr) (m ast.Expr, guards bool) {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return nil, false
	}
	recv := fn.Type().(*types.Signature).Recv()
	var on ast.Expr
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
		on = sel.X
	} else if len(c.Args) > 0 {
		on = c.Args[0] // atomic.LoadInt32(&x), or (*sync.Mutex).Lock(&mu)
	}
	switch fn.Pkg().Path() {
	case "sync":
		if recv == nil {
			return nil, false
		}
		switch _, name, _ := sysNamed(recv.Type()); name {
		case "Mutex", "RWMutex", "Locker":
			if strings.HasSuffix(fn.Name(), "Unlock") {
				return nil, false
			}
			return on, true
		case "Map":
			if slices.Contains([]string{"Store", "Delete", "Clear"}, fn.Name()) {
				return nil, false
			}
			return on, true
		case "WaitGroup", "Cond":
			if fn.Name() == "Wait" {
				return on, false
			}
		case "Once":
			return on, false
		}
	case "sync/atomic":
		if !strings.HasPrefix(fn.Name(), "Store") {
			return on, true
		}
	case "golang.org/x/sync/errgroup":
		if fn.Name() == "Wait" {
			return on, false
		}
	}
	return nil, false
}
