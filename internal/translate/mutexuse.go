package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// checkMutexUse rejects the uses of a mutex that are wrong on a path of a
// function, in one goroutine (issues #59 and #972).
//
// A sync.Mutex and a sync.RWMutex have no state in the model (sys.go): the
// calls do nothing. In Go, a second Lock of a mutex that the goroutine holds
// waits forever (a deadlock), and an Unlock of a mutex that is not locked is
// a fatal error that ends the program: no recover catches it. So a proof
// that a function returns would be wrong for such a function.
//
// The state of a mutex when the function starts is not known: a caller can
// hold it. So checkMutexUse follows the body from each state that the mutex
// can have at the start (startStates), on all the paths together, and drops a
// start for which one path has a misuse:
//
//   - a Lock of a mutex that is locked or read-locked, and an RLock of one
//     that is locked, or that a caller read-locked: a deadlock;
//   - an Unlock of a mutex that is not locked, and an RUnlock of one that is
//     not read-locked: a fatal error;
//   - a deferred call that is one of these, at a return or at a panic.
//
// If no start is left, the function is wrong for each caller, and that is an
// error. If one is left, the function is right for a caller that gives the
// mutex in that state (a helper that unlocks what its caller locked).
//
// A path is a path of the statements: a condition can be true and false each
// time, so `if a { mu.Lock() }; if a { mu.Unlock() }` is an error. A mutex in
// a new variable of the function, that nothing else can lock, is free at the
// start (freshMutexes). The body of a function literal is followed as a
// function of its own.
//
// It does not find a misuse through another function: a helper or a function
// literal that locks a mutex that the caller holds, a caller that does not hold
// the mutex that the function unlocks, or two names for one mutex.
// docs/trust.md has these limits, and the differential test (internal/diff,
// TestLockMisuse) shows them.
func (f *funcCtx) checkMutexUse(body *ast.BlockStmt) {
	if body == nil {
		return
	}
	if !f.isTrusted() {
		f.checkMutexCopies(body)
	}
	w := &mutexWalk{f: f, own: f.freshMutexes(body), keys: map[string]*mutexKey{}, dropped: map[string]map[lockState]token.Pos{},
		wrong: map[string]bool{}, catches: f.catchesPanic()}
	ast.Inspect(body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok {
			w.mutexOp(e) // a write before the first call changes the state too
		}
		_, isLit := n.(*ast.FuncLit)
		return !isLit
	})
	if st := w.stmts(body.List, mutexState{}); st != nil {
		w.atReturn(st, body.Rbrace, "a return")
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if lit, ok := n.(*ast.FuncLit); ok {
			f.checkMutexUse(lit.Body)
			return false // it looks at the literals in the literal
		}
		return true
	})
}

// isTrusted tells if the contract of the function is an axiom. It says nothing
// of a function that does not return, so a mutex that go2lean cannot follow is
// not an error in it.
func (f *funcCtx) isTrusted() bool { return f.fd != nil && docHas(f.fd.Doc, "//lean:trusted") }

// catchesPanic tells if a contract of the function can say what is true after
// a panic in it: it recovers, or it has //lean:on_panic.
func (f *funcCtx) catchesPanic() bool {
	return f.fd != nil && (f.t.recoverDefer(f.fd) != nil || docHas(f.fd.Doc, "//lean:on_panic"))
}

// lockState is the state of a mutex, with the locks of the goroutine only: a
// positive number is the number of read locks.
type lockState int

const (
	lockFree    lockState = 0
	lockHeld    lockState = -1
	lockMaxRead lockState = 8  // go2lean counts the read locks to here
	lockOver    lockState = 98 // more read locks than that, and the count is lost
	lockMany    lockState = 99 // a caller has more read locks than the function unlocks
)

// startStates has the states that a mutex can have when the function starts.
var startStates = func() []lockState {
	out := []lockState{lockFree, lockHeld}
	for n := lockState(1); n <= lockMaxRead; n++ {
		out = append(out, n)
	}
	return append(out, lockMany)
}()

// after gives the state after a call of a method in the state s, and the
// reason if the call is a fatal error or waits forever.
func (s lockState) after(method string) (next lockState, why string) {
	switch method {
	case "Lock":
		switch s {
		case lockFree:
			return lockHeld, ""
		case lockHeld:
			return s, "it is locked"
		}
		return s, "it is read-locked"
	case "RLock":
		switch s {
		case lockHeld:
			return s, "it is locked"
		case lockMaxRead:
			return lockOver, ""
		case lockOver, lockMany:
			return s, ""
		}
		return s + 1, ""
	case "Unlock":
		switch s {
		case lockHeld:
			return lockFree, ""
		case lockFree:
			return s, "this function unlocked it, or never locked it"
		}
		return s, "this function read-locked it, and did not lock it"
	}
	switch s { // RUnlock
	case lockFree:
		return s, "this function unlocked it, or never locked it"
	case lockHeld:
		return s, "this function locked it, and did not read-lock it"
	case lockOver:
		return s, "go2lean does not count so many read locks"
	case lockMany:
		return s, ""
	}
	return s - 1, ""
}

// mutexCase is what one or more paths to a point of the body give a mutex.
type mutexCase struct {
	start lockState // the state when the function starts
	now   lockState
	// deferred has the methods of the deferred calls, with a space before
	// each, in the order of the defer statements.
	deferred string
}

// mutexState has the cases of each mutex at a point of the body, by its key.
// A mutex with no entry has the cases of the start. A nil mutexState is a
// point that no path reaches.
type mutexState map[string]map[mutexCase]bool

func (s mutexState) clone() mutexState {
	if s == nil {
		return nil
	}
	out := mutexState{}
	for k, cases := range s {
		out[k] = maps.Clone(cases)
	}
	return out
}

// mutexKey names a mutex: two expressions with one id give one mutex, if no
// variable in them changes between the two.
type mutexKey struct {
	id    string
	name  string       // the Go text
	path  []mutexStep  // from the variable to the mutex
	index []*types.Var // the variables in the indexes
	fresh bool         // free at the start: see freshMutexes
}

// mutexStep is one step of a path: a variable, a field, a pointer or an index.
type mutexStep struct {
	text string
	kind byte // 'v', 'f', '*', 'i' (an index), 'c' (an index that is a constant)
	v    *types.Var
}

func pathID(path []mutexStep) string {
	var b strings.Builder
	for _, s := range path {
		b.WriteString(s.text)
	}
	return b.String()
}

// mayBe tells if two steps can be the same step.
func (s mutexStep) mayBe(o mutexStep) bool {
	isIndex := func(k byte) bool { return k == 'i' || k == 'c' }
	return s.text == o.text || isIndex(s.kind) && isIndex(o.kind) && (s.kind == 'i' || o.kind == 'i')
}

type mutexWalk struct {
	f *funcCtx
	// own has the variables of the body that freshMutexes finds.
	own  map[*types.Var]bool
	keys map[string]*mutexKey
	// dropped has the start states for which a path has a misuse, and its place.
	dropped map[string]map[lockState]token.Pos
	// wrong has the mutexes that have an error: one error for each is enough.
	wrong   map[string]bool
	targets []*jumpFrame
	catches bool
}

// jumpFrame is a statement that a break or a continue can leave.
type jumpFrame struct {
	loop      bool
	brk, cont mutexState
}

// starts gives the cases of a mutex when the function starts, or when a new
// value of a variable names a new mutex.
func (w *mutexWalk) starts(k *mutexKey) map[mutexCase]bool {
	out := map[mutexCase]bool{}
	for _, s := range startStates {
		if s == lockFree || !k.fresh {
			out[mutexCase{start: s, now: s}] = true
		}
	}
	return out
}

func (w *mutexWalk) cases(st mutexState, id string) map[mutexCase]bool {
	if c, ok := st[id]; ok {
		return c
	}
	return w.starts(w.keys[id])
}

// merge gives the state after two paths: the cases of both.
func (w *mutexWalk) merge(a, b mutexState) mutexState {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	out := mutexState{}
	for _, m := range []mutexState{a, b} {
		for id := range m {
			if out[id] == nil {
				out[id] = maps.Clone(w.cases(a, id))
				maps.Copy(out[id], w.cases(b, id))
			}
		}
	}
	return out
}

func equalStates(a, b mutexState) bool {
	return (a == nil) == (b == nil) && maps.EqualFunc(a, b, maps.Equal[map[mutexCase]bool, map[mutexCase]bool])
}

// freshMutexes finds the variables of the body that start with a new value
// (var x T, T{…}, &T{…}, new(T)) and whose mutexes nothing but the calls of
// their methods in the body uses: each use of the variable is such a call, or
// a value with no mutex in it (s.n). A function literal, a call that gets the
// variable, and a method of it can lock a mutex, so these are not fresh.
func (f *funcCtx) freshMutexes(body *ast.BlockStmt) map[*types.Var]bool {
	info := f.t.info
	fresh := map[*types.Var]bool{}
	declare := func(id *ast.Ident) {
		if v, ok := info.Defs[id].(*types.Var); ok {
			fresh[v] = true
		}
	}
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if len(n.Values) == 0 && !isPointerType(info.Defs[id].Type()) || len(n.Values) == len(n.Names) && f.newMutexes(n.Values[i]) {
					declare(id)
				}
			}
		case *ast.AssignStmt:
			if n.Tok == token.DEFINE && len(n.Lhs) == len(n.Rhs) {
				for i, l := range n.Lhs {
					if id, ok := l.(*ast.Ident); ok && f.newMutexes(n.Rhs[i]) {
						declare(id)
					}
				}
			}
		case *ast.Ident:
			if v, ok := info.Uses[n].(*types.Var); ok && fresh[v] && !f.plainUse(stack) {
				delete(fresh, v)
			}
		}
		return true
	})
	return fresh
}

// plainUse tells if the use of a variable at the end of the stack cannot lock
// a mutex of it, but in a call of a method of the mutex.
func (f *funcCtx) plainUse(stack []ast.Node) bool {
	for _, n := range stack {
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
	}
	i := len(stack) - 1
	e := stack[i].(ast.Expr)
	for ; i > 0; i-- {
		switch p := stack[i-1].(type) {
		case *ast.ParenExpr:
			e = p
			continue
		case *ast.StarExpr:
			e = p
			continue
		case *ast.IndexExpr:
			if p.X == e {
				e = p
				continue
			}
		case *ast.SelectorExpr:
			if s := f.t.info.Selections[p]; s != nil && s.Kind() == types.FieldVal {
				e = p
				continue
			}
			if i > 1 {
				if c, ok := stack[i-2].(*ast.CallExpr); ok && mutexMethod(f.t.callee(c)) != "" {
					return true
				}
			}
			return false
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) && !isPointerType(f.t.info.TypeOf(e)) {
				return true // a write of it: see assign
			}
		case *ast.SliceExpr:
			if p.X == e {
				return false // the slice has the same mutexes
			}
		case *ast.RangeStmt:
			if p.X == e {
				return true // checkMutexCopies finds a copy of an element
			}
		case *ast.CallExpr:
			if isBuiltinCall(f.t.info, p, "len") {
				return true
			}
		}
		break
	}
	ty := f.t.info.TypeOf(e)
	if p, ok := ty.Underlying().(*types.Pointer); ok && e == stack[len(stack)-1] {
		ty = p.Elem() // the variable is a pointer to the new value
	}
	return !hasMutex(ty)
}

// newMutexes tells if e is T{…}, &T{…} or new(T). checkMutexCopies finds a
// mutex in T{…} that is not new.
func (f *funcCtx) newMutexes(e ast.Expr) bool {
	e = ast.Unparen(e)
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		e = ast.Unparen(u.X)
	}
	switch e := e.(type) {
	case *ast.CallExpr:
		return isBuiltinCall(f.t.info, e, "new")
	case *ast.CompositeLit:
		return true
	}
	return false
}

// hasMutex tells if a value of type ty has a sync.Mutex or a sync.RWMutex in
// it: the type, a field or an element of an array.
func hasMutex(ty types.Type) bool {
	if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "sync" {
		return n.Obj().Name() == "Mutex" || n.Obj().Name() == "RWMutex"
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			if hasMutex(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Array:
		return hasMutex(u.Elem())
	}
	return false
}

// checkMutexCopies records an error for an assignment that copies a mutex: in
// Go the copy of a locked mutex is locked (go vet finds a copy too).
func (f *funcCtx) checkMutexCopies(body *ast.BlockStmt) {
	check := func(e ast.Expr) {
		switch ast.Unparen(e).(type) {
		case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr, *ast.IndexExpr:
		default:
			return // a new value, or the result of a call
		}
		if tv := f.t.info.Types[e]; tv.IsValue() && hasMutex(tv.Type) {
			f.t.errorf(e.Pos(), "a copy of %s, which has a mutex (in Go the copy of a locked mutex is locked, and the model of a mutex has no state; use a pointer)", types.ExprString(e))
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false // checkMutexUse looks at its body
		case *ast.AssignStmt:
			for i, e := range n.Rhs {
				if len(n.Lhs) == len(n.Rhs) && isBlank(n.Lhs[i]) {
					continue
				}
				check(e)
			}
		case *ast.ValueSpec:
			for _, e := range n.Values {
				check(e)
			}
		case *ast.CompositeLit:
			for _, e := range n.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					e = kv.Value
				}
				check(e)
			}
		case *ast.RangeStmt:
			if id, ok := n.Value.(*ast.Ident); ok && id.Name != "_" {
				if ty := f.t.info.TypeOf(id); ty != nil && hasMutex(ty) {
					f.t.errorf(id.Pos(), "a copy of an element of %s, which has a mutex (in Go the copy of a locked mutex is locked, and the model of a mutex has no state; use the index)", types.ExprString(n.X))
				}
			}
		}
		return true
	})
}

// mutexMethod gives the name of fn if it is Lock, Unlock, RLock or RUnlock of
// a sync.Mutex or a sync.RWMutex, or "".
func mutexMethod(fn *types.Func) string {
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "sync" {
		return ""
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() == nil {
		return ""
	}
	if _, name, _ := sysNamed(sig.Recv().Type()); name != "Mutex" && name != "RWMutex" {
		return ""
	}
	switch fn.Name() {
	case "Lock", "Unlock", "RLock", "RUnlock":
		return fn.Name()
	}
	return ""
}

// mutexOp gives the mutex and the method of a call of Lock, Unlock, RLock or
// RUnlock, or nil. A mutex that has no name is an error.
func (w *mutexWalk) mutexOp(e ast.Expr) (*mutexKey, string) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	method := mutexMethod(w.f.t.callee(c))
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if method == "" || !ok {
		return nil, ""
	}
	k := &mutexKey{name: types.ExprString(ast.Unparen(sel.X))}
	x := noAddress(sel.X)
	if k.path, ok = w.path(x, &k.index); !ok {
		w.limit(c.Pos(), method+" of the mutex "+k.name+", which can be another mutex each time (the model of a mutex has no state, so go2lean must follow it from its Lock to its Unlock; give the pointer to the struct that has it a name)")
		return nil, ""
	}
	if isPointerType(w.f.t.info.TypeOf(x)) {
		k.path = append(k.path, mutexStep{text: "*", kind: '*'})
	}
	k.id = pathID(k.path)
	if old := w.keys[k.id]; old != nil {
		return old, method
	}
	// What a new value points to is not new.
	pointers := 0
	for _, s := range k.path {
		if s.kind == '*' {
			pointers++
		}
	}
	root := k.path[0].v
	k.fresh = w.own[root] && (pointers == 0 || pointers == 1 && isPointerType(root.Type()))
	w.keys[k.id] = k
	return k, method
}

// limit records an error for code in which go2lean cannot follow a mutex, one
// time.
func (w *mutexWalk) limit(at token.Pos, text string) {
	if id := "at " + strconv.Itoa(int(at)); !w.wrong[id] && !w.f.isTrusted() {
		w.wrong[id] = true
		w.f.t.errorf(at, "%s", text)
	}
}

// noAddress gives x for &x, and e for another expression.
func noAddress(e ast.Expr) ast.Expr {
	e = ast.Unparen(e)
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		return ast.Unparen(u.X)
	}
	return e
}

// path gives the steps from a variable to e, or ok false if e is not a
// variable, or a field, a pointer or an element of one. index gets the
// variables in the indexes.
func (w *mutexWalk) path(e ast.Expr, index *[]*types.Var) (path []mutexStep, ok bool) {
	info := w.f.t.info
	deref := func(ty types.Type) types.Type {
		if p, isPtr := ty.Underlying().(*types.Pointer); isPtr {
			path = append(path, mutexStep{text: "*", kind: '*'})
			return p.Elem()
		}
		return ty
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if v, isVar := info.ObjectOf(x).(*types.Var); isVar {
			return []mutexStep{{text: varID(v), kind: 'v', v: v}}, true
		}
	case *ast.SelectorExpr:
		s := info.Selections[x]
		if s == nil {
			if v, isVar := info.Uses[x.Sel].(*types.Var); isVar { // a variable of another package
				return []mutexStep{{text: varID(v), kind: 'v', v: v}}, true
			}
			return nil, false
		}
		base := noAddress(x.X)
		if path, ok = w.path(base, index); !ok || s.Kind() != types.FieldVal {
			return nil, false
		}
		ty := info.TypeOf(base)
		for _, i := range s.Index() { // the embedded fields too
			st, isStruct := deref(ty).Underlying().(*types.Struct)
			if !isStruct {
				return nil, false
			}
			path = append(path, mutexStep{text: "." + st.Field(i).Name(), kind: 'f'})
			ty = st.Field(i).Type()
		}
		return path, true
	case *ast.StarExpr:
		base := noAddress(x.X)
		if path, ok = w.path(base, index); ok {
			deref(info.TypeOf(base))
		}
		return path, ok
	case *ast.IndexExpr:
		if path, ok = w.path(x.X, index); !ok {
			return nil, false
		}
		ty := deref(info.TypeOf(x.X))
		if _, isArray := ty.Underlying().(*types.Array); !isArray {
			path = append(path, mutexStep{text: "*", kind: '*'}) // a slice or a map
		}
		if v := info.Types[x.Index].Value; v != nil {
			text := v.ExactString()
			if n := constant.ToInt(v); n.Kind() == constant.Int {
				text = n.ExactString()
			}
			return append(path, mutexStep{text: "[" + text + "]", kind: 'c'}), true
		}
		text, ok := w.indexText(x.Index, index)
		return append(path, mutexStep{text: "[" + text + "]", kind: 'i'}), ok
	}
	return nil, false
}

// indexText names an index that has one value until a variable in it changes:
// a variable or a field, a constant, or an operation or a conversion of them.
func (w *mutexWalk) indexText(e ast.Expr, index *[]*types.Var) (string, bool) {
	if v := w.f.t.info.Types[e].Value; v != nil {
		return v.ExactString(), true
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident, *ast.SelectorExpr:
		if p, ok := w.path(x, index); ok {
			*index = append(*index, p[0].v)
			return pathID(p), true
		}
	case *ast.CallExpr:
		if w.f.t.info.Types[x.Fun].IsType() && len(x.Args) == 1 {
			text, ok := w.indexText(x.Args[0], index)
			return types.ExprString(x.Fun) + "(" + text + ")", ok
		}
	case *ast.BinaryExpr:
		a, ok1 := w.indexText(x.X, index)
		b, ok2 := w.indexText(x.Y, index)
		return "(" + a + x.Op.String() + b + ")", ok1 && ok2
	}
	return "", false
}

// varID names a variable: two variables can have one name.
func varID(v *types.Var) string { return v.Name() + "@" + strconv.Itoa(int(v.Pos())) }

// stmts follows a list of statements and gives the state after them.
func (w *mutexWalk) stmts(list []ast.Stmt, st mutexState) mutexState {
	for _, s := range list {
		if st != nil {
			st = w.stmt(s, st)
		}
	}
	return st
}

// stmt follows a statement from the state st, which it can change.
func (w *mutexWalk) stmt(s ast.Stmt, st mutexState) mutexState {
	switch s := s.(type) {
	case *ast.ExprStmt:
		if k, m := w.mutexOp(s.X); k != nil {
			w.op(s.X.Pos(), k, m, st)
			break
		}
		switch w.ends(s.X) {
		case "panic":
			w.atReturn(st, s.Pos(), "a panic")
			return nil
		case "exit":
			return nil
		}
	case *ast.DeferStmt:
		if k, m := w.mutexOp(s.Call); k != nil {
			w.deferOp(s, k, m, st)
		}
	case *ast.DeclStmt:
		if g, ok := s.Decl.(*ast.GenDecl); ok {
			for _, spec := range g.Specs {
				if v, ok := spec.(*ast.ValueSpec); ok {
					for _, id := range v.Names {
						w.assign(id, st)
					}
				}
			}
		}
	case *ast.AssignStmt:
		for _, l := range s.Lhs {
			w.assign(l, st)
		}
	case *ast.IncDecStmt:
		w.assign(s.X, st)
	case *ast.ReturnStmt:
		w.atReturn(st, s.Pos(), "a return")
		return nil
	case *ast.BranchStmt:
		return w.jump(s, st)
	case *ast.BlockStmt:
		return w.stmts(s.List, st)
	case *ast.LabeledStmt:
		return w.stmt(s.Stmt, st)
	case *ast.IfStmt:
		st = w.init(s.Init, st)
		then := w.stmts(s.Body.List, st.clone())
		if s.Else != nil {
			st = w.stmt(s.Else, st)
		}
		return w.merge(then, st)
	case *ast.ForStmt:
		st = w.init(s.Init, st)
		return w.loop(st, s.Cond == nil, func(st mutexState) mutexState { return w.stmts(s.Body.List, st) },
			func(st mutexState) mutexState { return w.init(s.Post, st) })
	case *ast.RangeStmt:
		return w.loop(st, false, func(st mutexState) mutexState {
			for _, e := range []ast.Expr{s.Key, s.Value} {
				if e != nil {
					w.assign(e, st)
				}
			}
			return w.stmts(s.Body.List, st)
		}, nil)
	case *ast.SwitchStmt:
		return w.clauses(s.Body, w.init(s.Init, st), false)
	case *ast.TypeSwitchStmt:
		return w.clauses(s.Body, w.init(s.Init, st), false)
	case *ast.SelectStmt:
		return w.clauses(s.Body, st, true)
	}
	return st
}

// ends tells if a call ends the function: "panic" for a panic, which runs the
// deferred calls, "exit" for the end of the process, or "".
func (w *mutexWalk) ends(e ast.Expr) string {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return ""
	}
	if isBuiltinCall(w.f.t.info, c, "panic") {
		return "panic"
	}
	if fn := w.f.t.callee(c); fn != nil && fn.Pkg() != nil {
		switch fn.FullName() {
		case "os.Exit", "log.Fatal", "log.Fatalf", "log.Fatalln":
			return "exit"
		}
	}
	return ""
}

// init follows the init or the post statement of an if, a for or a switch.
func (w *mutexWalk) init(s ast.Stmt, st mutexState) mutexState {
	if s == nil || st == nil {
		return st
	}
	return w.stmt(s, st)
}

// jump follows a break, a continue or a fallthrough: no path goes on after it,
// but for the fallthrough, the last statement of its case. lowerJumps writes a
// goto, and a break and a continue with a label, as variables and conditions.
func (w *mutexWalk) jump(s *ast.BranchStmt, st mutexState) mutexState {
	if s.Tok == token.FALLTHROUGH {
		return st
	}
	if s.Tok == token.GOTO || s.Label != nil {
		if len(w.keys) > 0 {
			w.limit(s.Pos(), "a jump to a label in a function that uses a mutex")
		}
		return nil
	}
	for _, t := range slices.Backward(w.targets) {
		if s.Tok == token.CONTINUE && !t.loop {
			continue
		}
		if s.Tok == token.BREAK {
			t.brk = w.merge(t.brk, st)
		} else {
			t.cont = w.merge(t.cont, st)
		}
		break
	}
	return nil
}

// assign follows a write of the variable, the field or the element l: a mutex
// in it is a new one, and an expression of a mutex that uses l can name another
// mutex after it.
func (w *mutexWalk) assign(l ast.Expr, st mutexState) {
	var index []*types.Var
	to, ok := w.path(l, &index)
	if !ok || isBlank(l) {
		return
	}
	ident, isIdent := l.(*ast.Ident)
	isNew := isIdent && w.f.t.info.Defs[ident] != nil
	for _, id := range slices.Sorted(maps.Keys(w.keys)) {
		k := w.keys[id]
		in := len(to) <= len(k.path)
		for i := 0; in && i < len(to); i++ {
			in = to[i].mayBe(k.path[i])
		}
		value := in && !slices.ContainsFunc(k.path[len(to):], func(s mutexStep) bool { return s.kind == '*' })
		if in && isNew && (value || k.fresh) {
			st[id] = w.starts(k) // a new mutex, which no deferred call uses
			continue
		}
		if value { // the mutex is a part of l
			cases := map[mutexCase]bool{}
			for c := range w.cases(st, id) {
				c.now = lockFree
				cases[c] = true
			}
			if pathID(to) != pathID(k.path[:len(to)]) {
				maps.Copy(cases, w.cases(st, id)) // perhaps another element
			}
			st[id] = cases
			continue
		}
		if !in && !slices.ContainsFunc(k.index, func(v *types.Var) bool { return v == to[0].v }) {
			continue
		}
		// The expression can name another mutex after the write, or the same one.
		for c := range w.cases(st, id) {
			_, dropped := w.dropped[id][c.start]
			if !dropped && !w.wrong[id] && (c.now != c.start || c.deferred != "") {
				w.wrong[id] = true
				w.f.t.errorf(l.Pos(), "a write of %s, so that %s can name another mutex, after a call or a defer of a method of the mutex that it names here (the model of a mutex has no state, and go2lean does not follow the two mutexes; use another variable, or unlock the mutex first)", types.ExprString(l), k.name)
			}
		}
	}
}

// loop follows the body of a loop until one more run of it gives no new case.
// It runs any number of times.
func (w *mutexWalk) loop(st mutexState, forever bool, body, post func(mutexState) mutexState) mutexState {
	t := &jumpFrame{loop: true}
	w.targets = append(w.targets, t)
	defer func() { w.targets = w.targets[:len(w.targets)-1] }()
	for {
		end := w.merge(body(st.clone()), t.cont.clone())
		if post != nil {
			end = post(end)
		}
		next := w.merge(st, end)
		if equalStates(next, st) {
			break
		}
		st = next
	}
	if forever {
		return t.brk
	}
	return w.merge(st, t.brk)
}

// clauses follows the cases of a switch or a select: one of them runs, or none
// if there is no default (a select waits for one).
func (w *mutexWalk) clauses(body *ast.BlockStmt, st mutexState, hasDefault bool) mutexState {
	t := &jumpFrame{}
	w.targets = append(w.targets, t)
	defer func() { w.targets = w.targets[:len(w.targets)-1] }()
	var out, prev mutexState
	for _, c := range body.List {
		var list []ast.Stmt
		switch c := c.(type) {
		case *ast.CaseClause:
			list = c.Body
			hasDefault = hasDefault || c.List == nil
		case *ast.CommClause:
			list = c.Body
		}
		res := w.stmts(list, w.merge(st.clone(), prev))
		prev = nil
		if len(list) > 0 {
			if b, ok := list[len(list)-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				prev = res
				continue
			}
		}
		out = w.merge(out, res)
	}
	if !hasDefault {
		out = w.merge(out, st)
	}
	return w.merge(out, t.brk)
}

// step gives each case of the mutex to next, which gives the case after a call
// or why the call is a misuse. It drops the start states with a misuse. If no
// start is left, bad is true, and c, why and paths explain it: paths tells if
// the mutex has another state on another path to this point.
func (w *mutexWalk) step(at token.Pos, k *mutexKey, st mutexState, next func(mutexCase) (mutexCase, string)) (c mutexCase, why string, paths, bad bool) {
	if w.wrong[k.id] {
		return
	}
	dropped := w.dropped[k.id]
	if dropped == nil {
		dropped = map[lockState]token.Pos{}
		w.dropped[k.id] = dropped
	}
	in := maps.Clone(w.cases(st, k.id))
	maps.DeleteFunc(in, func(c mutexCase, _ bool) bool { _, ok := dropped[c.start]; return ok })
	out := map[mutexCase]bool{}
	for _, from := range slices.SortedFunc(maps.Keys(in), mutexCase.compare) {
		to, reason := next(from)
		if reason == "" {
			out[to] = true
			continue
		}
		if why == "" || c.fromCaller() && !from.fromCaller() {
			c, why = from, reason
		}
		if _, ok := dropped[from.start]; !ok {
			dropped[from.start] = at
		}
	}
	maps.DeleteFunc(out, func(c mutexCase, _ bool) bool { _, ok := dropped[c.start]; return ok })
	st[k.id] = out
	if why == "" {
		return
	}
	for s := range w.starts(k) {
		if _, ok := dropped[s.start]; !ok {
			return
		}
	}
	for o := range in {
		paths = paths || o.start == c.start && o != c
	}
	w.wrong[k.id] = true
	return c, why, paths, true
}

// fromCaller tells if the mutex has a lock that a caller made, and no other.
func (c mutexCase) fromCaller() bool { return c.start != lockFree && c.now == c.start }

// compare orders the cases, with the free start first.
func (c mutexCase) compare(o mutexCase) int {
	rank := func(s lockState) int { return slices.Index(startStates, s) }
	if d := rank(c.start) - rank(o.start); d != 0 {
		return d
	}
	if d := int(c.now) - int(o.now); d != 0 {
		return d
	}
	return strings.Compare(c.deferred, o.deferred)
}

// op follows a call of a method of a mutex.
func (w *mutexWalk) op(at token.Pos, k *mutexKey, method string, st mutexState) {
	w.sameMutex(at, k, method, st)
	c, _, paths, bad := w.step(at, k, st, func(c mutexCase) (mutexCase, string) {
		next, why := c.now.after(method)
		if method == "RLock" && c.start > lockFree && c.now > lockFree {
			// Package sync does not permit it: with a Lock that waits between
			// the two, the goroutine waits for itself.
			why = "a caller read-locked it"
		}
		c.now = next
		return c, why
	})
	if !bad {
		w.mayPanic(at, st)
		return
	}
	t := w.f.t
	if why := w.otherPath(k, c); why != "" {
		t.errorf(at, "%s %s of %s, %s (in Go a wrong call is a fatal error that ends the program, or a deadlock; the model of a mutex has no state)", article(method), method, k.name, why)
		return
	}
	where := ""
	if paths {
		where = " on a path to this line"
	}
	const deadlock, noState = "in Go the goroutine waits for itself forever: a deadlock", "the model of a mutex has no state"
	switch {
	case method == "Lock" && c.now == lockHeld:
		t.errorf(at, "a second Lock of %s, which this function locked%s (%s; %s)", k.name, where, deadlock, noState)
	case method == "Lock":
		t.errorf(at, "a Lock of %s, which this function read-locked%s (%s; %s)", k.name, where, deadlock, noState)
	case method == "RLock":
		t.errorf(at, "an RLock of %s, which this function locked%s (%s; %s)", k.name, where, deadlock, noState)
	case method == "Unlock" && c.now == lockFree:
		t.errorf(at, "an Unlock of %s, which this function unlocked or never locked%s (in Go a fatal error ends the program: unlock of unlocked mutex; %s)", k.name, where, noState)
	case method == "Unlock":
		t.errorf(at, "an Unlock of %s, which this function read-locked%s (in Go a fatal error ends the program: Unlock of unlocked RWMutex; use RUnlock)", k.name, where)
	case c.now == lockFree:
		t.errorf(at, "an RUnlock of %s, which this function unlocked or never locked%s (in Go a fatal error ends the program: RUnlock of unlocked RWMutex; %s)", k.name, where, noState)
	case c.now == lockHeld:
		t.errorf(at, "an RUnlock of %s, which this function locked%s (in Go a fatal error ends the program: RUnlock of unlocked RWMutex; use Unlock)", k.name, where)
	default:
		t.errorf(at, "an RUnlock of %s, which this function read-locked more than %d times (go2lean does not count more read locks, and %s)", k.name, lockMaxRead, noState)
	}
}

func article(method string) string {
	if method == "Lock" {
		return "a"
	}
	return "an"
}

// otherPath gives the text of an error for a misuse in a state that a caller
// would have to give the mutex, or "" if the function gave it that state.
func (w *mutexWalk) otherPath(k *mutexKey, c mutexCase) string {
	if !c.fromCaller() {
		return ""
	}
	return "but line " + strconv.Itoa(w.f.t.fset.Position(w.dropped[k.id][lockFree]).Line) + " is wrong if no one holds the mutex when the function starts, and this line is wrong if a caller holds it"
}

// sameMutex records an error for a call of a method of xs[i].mu while the
// function holds xs[j].mu, or changed it: i and j can be equal.
func (w *mutexWalk) sameMutex(at token.Pos, k *mutexKey, method string, st mutexState) {
	for _, id := range slices.Sorted(maps.Keys(st)) {
		o := w.keys[id]
		if id == k.id || w.wrong[id] || w.wrong[k.id] || len(o.path) != len(k.path) || !slices.EqualFunc(o.path, k.path, mutexStep.mayBe) {
			continue
		}
		for c := range st[id] {
			if c.now != c.start || c.deferred != "" {
				w.wrong[k.id] = true
				w.f.t.errorf(at, "%s %s of %s after a call of a method of %s, which can be the same mutex (in Go a second Lock or Unlock is a deadlock or a fatal error; the model of a mutex has no state)", article(method), method, k.name, o.name)
				break
			}
		}
	}
}

// deferOp adds a deferred call to the cases of the mutex.
func (w *mutexWalk) deferOp(at *ast.DeferStmt, k *mutexKey, method string, st mutexState) {
	if slices.ContainsFunc(w.targets, func(t *jumpFrame) bool { return t.loop }) {
		return // deferStmt gives the error for a defer in a loop
	}
	w.sameMutex(at.Pos(), k, method, st)
	_, _, _, bad := w.step(at.Pos(), k, st, func(c mutexCase) (mutexCase, string) {
		if method == "Unlock" && strings.HasSuffix(c.deferred, " Unlock") {
			return c, "a second deferred Unlock"
		}
		c.deferred += " " + method
		return c, ""
	})
	if bad {
		w.f.t.errorf(at.Pos(), "a second deferred Unlock of %s (in Go the two run at the return, and the second is a fatal error that ends the program: unlock of unlocked mutex; the model of a mutex has no state)", k.name)
		return
	}
	w.mayPanic(at.Pos(), st)
}

// mayPanic checks the deferred calls at a point where a later panic would run
// them, if a contract can say what is true after the panic.
func (w *mutexWalk) mayPanic(at token.Pos, st mutexState) {
	if w.catches {
		w.atReturn(st, at, "a place that a later panic can leave, and")
	}
}

// atReturn runs the deferred calls of each case at a return or a panic, the
// last call first.
func (w *mutexWalk) atReturn(st mutexState, at token.Pos, what string) {
	for _, id := range slices.Sorted(maps.Keys(st)) {
		k, call := w.keys[id], map[mutexCase]string{}
		c, why, paths, bad := w.step(at, k, st, func(c mutexCase) (mutexCase, string) {
			now := c.now
			for _, m := range slices.Backward(strings.Fields(c.deferred)) {
				var why string
				if now, why = now.after(m); why != "" {
					call[c] = m
					return c, why
				}
			}
			return c, ""
		})
		if !bad {
			continue
		}
		if other := w.otherPath(k, c); other != "" {
			why = other
		} else if paths {
			why += ", on a path to this line"
		}
		end := "a fatal error ends the program"
		if strings.HasSuffix(call[c], "Lock") && !strings.HasSuffix(call[c], "Unlock") {
			end = "the goroutine waits forever"
		}
		w.f.t.errorf(at, "%s where the deferred %s of %s runs, but %s (in Go %s; the model of a mutex has no state)", what, call[c], k.name, strings.TrimPrefix(why, "but "), end)
	}
}
