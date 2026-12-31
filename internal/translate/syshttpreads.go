package translate

import (
	"go/ast"
	"go/types"
)

// Shared memory that the handlers of a server only read (#928).
//
// httpListen runs the handlers one after the other in its own goroutine, and
// that hides what Go does with shared memory: requests run at the same time,
// and go on after ListenAndServe has returned. So a handler that reads captured
// memory has a goroutine of its own in the model, from the registration of the
// server on (httpRequests). It does one of the reads, at any time, and ends.
// The handler itself does not know the values.
//
// One read is enough for any number of requests with any number of reads:
//   - A request writes no shared memory, and what it reads goes nowhere but to
//     its response. So the other goroutines cannot see that a read happened.
//   - A race is between two accesses, and one is a write, which no request
//     has. So one read and the write show it.
//   - A request that holds a lock delays the others, and always lets go, as a
//     section has only reads. A delay gives no new state of their memory: they
//     could have been late without it. This needs that no goroutine can tell
//     a delay. TryLock could, and a system does not have it.
//
// The goroutine ends, so it does not hide a deadlock of the rest of the
// program (Conc.deadlocked needs a state with no step).

// httpRead gives the number of statements, from list[0] on, that are one read
// of captured memory by the handler lit, or 0: x := e with a new x, or
// m.Lock(), such reads, and m.Unlock() (or RLock and RUnlock). vars are the
// new variables.
func (t *translator) httpRead(lit *ast.FuncLit, list []ast.Stmt) (n int, vars []types.Object) {
	if v := t.httpReadVar(lit, list[0]); v != nil {
		return 1, []types.Object{v}
	}
	m, name := t.httpLock(lit, list[0])
	until := map[string]string{"Lock": "Unlock", "RLock": "RUnlock"}[name]
	if until == "" {
		return 0, nil
	}
	for i, st := range list[1:] {
		if u, name := t.httpLock(lit, st); name == until && u == m {
			return i + 2, vars
		}
		v := t.httpReadVar(lit, st)
		if v == nil {
			return 0, nil
		}
		vars = append(vars, v)
	}
	return 0, nil
}

// httpReadVar gives the variable x of x := e, for a captured variable e or a
// field of a captured struct, or nil. The type is a string, a number or a
// boolean with no name: fmt can run a method of a named one.
func (t *translator) httpReadVar(lit *ast.FuncLit, st ast.Stmt) types.Object {
	x, e := t.httpDecl(st)
	if x == nil || !t.httpCaptured(lit, e) {
		return nil
	}
	b, ok := types.Unalias(t.info.TypeOf(e)).(*types.Basic)
	if !ok || b.Info()&(types.IsString|types.IsInteger|types.IsBoolean) == 0 {
		return nil
	}
	return x
}

// httpLock gives the text of the lock and the name of the method of a call of
// a captured sync.Mutex or sync.RWMutex.
func (t *translator) httpLock(lit *ast.FuncLit, st ast.Stmt) (lock, method string) {
	s, ok := st.(*ast.ExprStmt)
	if !ok {
		return "", ""
	}
	c, ok := ast.Unparen(s.X).(*ast.CallExpr)
	if !ok {
		return "", ""
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || !t.httpCaptured(lit, sel.X) {
		return "", ""
	}
	path, name, _ := sysNamed(t.info.TypeOf(sel.X))
	if path != "sync" || name != "Mutex" && name != "RWMutex" {
		return "", ""
	}
	return types.ExprString(ast.Unparen(sel.X)), sel.Sel.Name
}

// httpCaptured says that e is a variable of the function around the handler,
// or a field of one.
func (t *translator) httpCaptured(lit *ast.FuncLit, e ast.Expr) bool {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok := t.info.Uses[e].(*types.Var)
		return ok && !isGlobalVar(v) && v.Pkg() == t.pkg && (v.Pos() < lit.Pos() || lit.End() <= v.Pos())
	case *ast.SelectorExpr:
		sel := t.info.Selections[e]
		return sel != nil && sel.Kind() == types.FieldVal && len(sel.Index()) == 1 && t.httpCaptured(lit, e.X)
	}
	return false
}

// httpReads makes the function of the goroutine that does the reads of each
// handler that has some, and gives them in the order of the code.
func (t *translator) httpReads(servers []*sysHTTPServer) []*ast.FuncDecl {
	var out []*ast.FuncDecl
	for _, s := range servers {
		for _, lit := range s.handlers {
			var reads [][]ast.Stmt
			find := func(list []ast.Stmt) {
				for i := 0; i < len(list); i++ {
					if n, _ := t.httpRead(lit, list[i:]); n > 0 {
						reads = append(reads, list[i:i+n])
						i += n - 1
					}
				}
			}
			ast.Inspect(lit.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.BlockStmt:
					find(n.List)
				case *ast.CommClause:
					find(n.Body)
				}
				return true
			})
			if len(reads) == 0 {
				continue
			}
			// The literal has the place of the handler, so that sysCaptures
			// finds the same variables around it.
			body := &ast.BlockStmt{Lbrace: lit.Body.Lbrace, Rbrace: lit.Body.Rbrace}
			for _, r := range reads {
				body.List = append(body.List, &ast.BlockStmt{Lbrace: r[0].Pos(), List: r, Rbrace: r[len(r)-1].End()})
			}
			req := &ast.FuncLit{Type: &ast.FuncType{Func: lit.Type.Func, Params: &ast.FieldList{}}, Body: body}
			t.info.Types[req] = types.TypeAndValue{Type: types.NewSignatureType(nil, nil, nil, nil, nil, false)}
			t.sysHTTP.requests[lit] = req
			t.sysHTTP.reads[req] = true
			out = append(out, t.sysLit(req))
		}
	}
	return out
}

// httpRequests translates the body that httpReads makes: one of its reads.
func (sf *sysFunc) httpRequests(index map[*ast.FuncDecl]int) {
	end := sf.newLabel()
	for i, read := range sf.fd.Body.List {
		next := sf.newLabel()
		if i < len(sf.fd.Body.List)-1 {
			sf.either(read, next)
		}
		sf.block(read.(*ast.BlockStmt).List, index)
		sf.jmp(read, end)
		sf.setLabel(next)
	}
	sf.setLabel(end)
}

// startRequests starts the goroutines of the reads.
func (sf *sysFunc) startRequests(s *sysHTTPServer, at ast.Node) {
	for _, lit := range s.handlers {
		if req := sf.t.sysHTTP.requests[lit]; req != nil {
			sf.spawn(req, at)
		}
	}
}
