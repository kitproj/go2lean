package translate

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"sync"
)

// Waits that go2lean cannot rule out in the code that a //lean:trusted function runs (issue
// #1183).
//
// To wait for another goroutine, a function needs something that the two share: a mutex, a
// channel, a context, or a function value or an interface that has one. It makes it itself, gets
// it from its caller, or takes it out of a package-level variable. acquiresHere sees a use of what
// comes from a caller. canWait asks for less in the third case: each use of a package-level
// variable that can hold such a thing counts, and go2lean does not ask what the body does with
// it. This holds for the trusted function and for each function that it can call.

// canWait says why code that fn runs can wait for something that comes from a package-level
// variable, or is "".
func (t *translator) canWait(fn *types.Func) string {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		why, known := t.depFactsOf(fn.Pkg()).waits[funcKey(fn)]
		if !known {
			return "go2lean cannot read " + fn.Pkg().Path()
		}
		return why
	}
	if t.waiting == nil {
		t.waiting = map[*types.Func]string{}
		calls := map[*types.Func][]*types.Func{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return
			}
			t.waiting[fn] = t.canWaitHere(fd, fn)
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				for _, g := range t.calledBy(n) {
					if g.Pkg() == t.pkg {
						calls[fn] = append(calls[fn], g)
					} else if why := t.canWait(g); why != "" && t.waiting[fn] == "" {
						t.waiting[fn] = why
					}
				}
				return true
			})
		})
		for changed := true; changed; {
			changed = false
			t.eachFunc(func(_ *ast.FuncDecl, fn *types.Func) {
				for _, g := range calls[fn] {
					if t.waiting[fn] == "" && t.waiting[g] != "" {
						t.waiting[fn], changed = t.waiting[g], true
					}
				}
			})
		}
	}
	return t.waiting[fn]
}

// canWaitHere is canWait for the body of fd itself.
func (t *translator) canWaitHere(fd *ast.FuncDecl, fn *types.Func) (why string) {
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		id, ok := n.(*ast.Ident)
		if !ok || why != "" {
			return true
		}
		if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && isGlobalVar(v) && t.takesSync(v, stack) {
			why = fn.Name() + " uses the package-level variable " + v.Name() + ", which can hold a mutex, a channel, a context or a function"
		}
		return true
	})
	return why
}

// takesSync tells if the use of the package-level variable v at the end of the stack takes
// something out of it that code can wait for.
func (t *translator) takesSync(v *types.Var, stack []ast.Node) bool {
	place, parent := t.wholePlace(stack)
	if parent == nil {
		return true
	}
	ty := t.typeOf(place)
	if ty == nil {
		return true
	}
	if sel, ok := place.(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
		if path, _, _ := sysNamed(t.typeOf(sel.X)); path == "time" {
			return false // the C of a time.Timer
		}
	}
	switch p := parent.(type) {
	case *ast.SelectorExpr: // a method
		if path, _, _ := sysNamed(ty); path == "sync" || path == "sync/atomic" {
			return false // acquiresHere looks at it
		}
	case *ast.AssignStmt:
		if p.Tok == token.ASSIGN && slices.Contains(p.Lhs, place) {
			return false
		}
	case *ast.BinaryExpr:
		if isNil(t.info, p.X) || isNil(t.info, p.Y) {
			return false
		}
	case *ast.CallExpr:
		if place != p.Fun && (isBuiltinCall(t.info, p, "len") || isBuiltinCall(t.info, p, "cap")) {
			return false
		}
	}
	if place == stack[len(stack)-1] && t.isKnownFunc(v) {
		return false
	}
	return t.holdsSync(ty)
}

// isKnownFunc tells if v is a variable like var now = time.Now, which always holds this function
// of the library.
func (t *translator) isKnownFunc(v *types.Var) bool {
	if v.Pkg() != t.pkg || v.Exported() {
		return false
	}
	known := false
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ValueSpec:
				for i, id := range n.Names {
					if t.info.Defs[id] == v && len(n.Values) == len(n.Names) {
						if sel, ok := ast.Unparen(n.Values[i]).(*ast.SelectorExpr); ok && t.info.Selections[sel] == nil {
							fn, ok := t.info.Uses[sel.Sel].(*types.Func)
							known = ok && !t.ofProgram(fn.Pkg()) && fn.Pkg().Path() != "sync/atomic"
						}
					}
				}
			}
			return true
		})
	}
	return known && !t.isChanged(v)
}

// isChanged tells if a statement can change the package-level variable v of the package.
func (t *translator) isChanged(v *types.Var) (changed bool) {
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && t.info.Uses[id] == v
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				changed = changed || slices.ContainsFunc(n.Lhs, is)
			case *ast.RangeStmt:
				changed = changed || n.Key != nil && is(n.Key) || n.Value != nil && is(n.Value)
			case *ast.UnaryExpr:
				changed = changed || n.Op == token.AND && is(n.X)
			}
			return true
		})
	}
	return changed
}

func (t *translator) ofProgram(p *types.Package) bool {
	return p == t.pkg || t.isDep(p)
}

// holdsSync tells if a value of the type can hold something that code can wait for.
func (t *translator) holdsSync(ty types.Type) bool {
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		ty = types.Unalias(ty)
		if ty == nil || seen[ty] {
			return false
		}
		seen[ty] = true
		n, ok := ty.(*types.Named)
		library := ok && !t.ofProgram(n.Obj().Pkg()) // also error, with no package
		if library {
			// Another type of the library: docs/subset.md says what go2lean does not see.
			switch path, name, _ := sysNamed(ty); path {
			case "sync", "sync/atomic":
				return true
			case "context":
				return name == "Context"
			case "container/list", "container/ring":
				return true // an any
			case "io":
				if name == "PipeReader" || name == "PipeWriter" {
					return true
				}
			}
			if _, isFunc := ty.Underlying().(*types.Signature); isFunc {
				return true
			}
			for a := range n.TypeArgs().Types() {
				if holds(a) {
					return true
				}
			}
			if !types.IsInterface(ty) {
				return false
			}
		}
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			return holds(u.Elem())
		case *types.Slice:
			return holds(u.Elem())
		case *types.Array:
			return holds(u.Elem())
		case *types.Map:
			return holds(u.Key()) || holds(u.Elem())
		case *types.Chan, *types.Signature, *types.TypeParam:
			return true
		case *types.Struct:
			for f := range u.Fields() {
				if holds(f.Type()) {
					return true
				}
			}
		case *types.Tuple: // v, ok := m[k]
			for v := range u.Variables() {
				if holds(v.Type()) {
					return true
				}
			}
		case *types.Interface:
			if u.NumMethods() == 0 {
				return true
			}
			for m := range u.Methods() {
				if !library && t.syncMethod(u, m.Name()) {
					return true
				}
				// A type of the program with the method can be in it.
				for _, g := range t.namedMethods(m.Name()) {
					if holds(g.Type().(*types.Signature).Recv().Type()) {
						return true
					}
				}
			}
		}
		return false
	}
	return holds(ty)
}

// syncDecls has the methods of the types of the library that acquire, as interfaces: a value of
// such a type can be in an interface of a package that does not import the type. An io.PipeReader
// is not here: each io.Reader can be one, and docs/subset.md says so.
const syncDecls = `package p

type (
	Mutex interface { Lock(); TryLock() bool; Unlock() }
	RWMutex interface { Lock(); TryLock() bool; Unlock(); RLock(); TryRLock() bool; RUnlock() }
	WaitGroup interface { Add(int); Done(); Go(func()); Wait() }
	Group interface { Go(func() error); TryGo(func() error) bool; SetLimit(int); Wait() error }
	Cond interface { Wait(); Signal(); Broadcast() }
	Once interface { Do(func()) }
	Pool interface { Get() any; Put(any) }
	Map interface {
		Load(any) (any, bool); Store(any, any); LoadOrStore(any, any) (any, bool)
		LoadAndDelete(any) (any, bool); Delete(any); Swap(any, any) (any, bool)
		CompareAndSwap(any, any, any) bool; CompareAndDelete(any, any) bool
		Range(func(any, any) bool); Clear()
	}
	Bool interface { Load() bool; Store(bool); Swap(bool) bool; CompareAndSwap(bool, bool) bool }
	Value interface { Load() any; Store(any); Swap(any) any; CompareAndSwap(any, any) bool }
	Integer[T any] interface {
		Load() T; Store(T); Swap(T) T; CompareAndSwap(T, T) bool; Add(T) T; And(T) T; Or(T) T
	}
	Int32 = Integer[int32]
	Int64 = Integer[int64]
	Uint32 = Integer[uint32]
	Uint64 = Integer[uint64]
	Uintptr = Integer[uintptr]
	Pointer[T any] interface { Load() *T; Store(*T); Swap(*T) *T; CompareAndSwap(*T, *T) bool }
	Context interface { Done() <-chan struct{}; Err() error; Value(any) any }
)
`

// syncReleases has the methods of syncDecls that do not acquire.
var syncReleases = []string{"Unlock", "RUnlock", "Add", "Done", "Go", "TryGo", "SetLimit", "Signal", "Broadcast", "Put", "Store", "Delete", "Clear", "Value"}

var syncScope = sync.OnceValue(func() *types.Scope {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "sync.go", syncDecls, 0)
	if err != nil {
		panic(err)
	}
	p, err := (&types.Config{}).Check("p", fset, []*ast.File{f}, nil)
	if err != nil {
		panic(err)
	}
	return p.Scope()
})

// syncMethod tells if the method name of the interface i can be one that acquires: of a type of
// syncDecls, or of a type of the program that embeds a type of the library.
func (t *translator) syncMethod(i *types.Interface, name string) bool {
	if !slices.Contains(syncReleases, name) {
		for _, n := range syncScope().Names() {
			ty := syncScope().Lookup(n).Type()
			if tn, ok := ty.(*types.Named); ok && tn.TypeParams().Len() > 0 && n == "Integer" {
				continue // Int32 and the others
			}
			if syncHas(ty, i, name) {
				return true
			}
		}
	}
	for _, p := range append(t.programImports(), t.pkg) {
		for _, n := range p.Scope().Names() {
			tn, ok := p.Scope().Lookup(n).(*types.TypeName)
			if !ok || tn.IsAlias() || types.IsInterface(tn.Type()) {
				continue
			}
			o, _, _ := types.LookupFieldOrMethod(types.NewPointer(tn.Type()), true, p, name)
			if m, ok := o.(*types.Func); ok && !t.ofProgram(m.Pkg()) {
				if does, _ := acquireFunc(m); does {
					return true
				}
			}
		}
	}
	return false
}

// syncHas tells if the type ty of syncDecls has the method name, and each one of i.
func syncHas(ty types.Type, i *types.Interface, name string) bool {
	if o, _, _ := types.LookupFieldOrMethod(ty, true, nil, name); o == nil {
		return false
	}
	var ptr types.Type // of a Pointer
	for m := range i.Methods() {
		if m.Name() == "Deadline" {
			continue // of a Context
		}
		o, _, _ := types.LookupFieldOrMethod(ty, true, nil, m.Name())
		if o == nil {
			return false
		}
		a, b := o.Type().(*types.Signature), m.Type().(*types.Signature)
		if tn, ok := ty.(*types.Named); ok && tn.TypeParams().Len() > 0 {
			// Any type of a pointer will do, the same one in each method.
			for _, l := range [][2]*types.Tuple{{a.Params(), b.Params()}, {a.Results(), b.Results()}} {
				if l[0].Len() != l[1].Len() {
					return false
				}
				for k := range l[0].Len() {
					x, y := l[0].At(k).Type(), l[1].At(k).Type()
					if _, isPtr := x.(*types.Pointer); isPtr {
						if _, ok := y.Underlying().(*types.Pointer); !ok || ptr != nil && !types.Identical(ptr, y) {
							return false
						}
						ptr = y
					} else if !types.Identical(x, y) {
						return false
					}
				}
			}
		} else if !types.Identical(a, b) {
			return false
		}
	}
	return true
}

// acquireMethod is acquireFunc for fn, also for a method of an interface of the program that a type
// of the library with a lock can have.
func (t *translator) acquireMethod(fn *types.Func) (does, guards bool) {
	if does, guards := acquireFunc(fn); does {
		return does, guards
	}
	if r := fn.Type().(*types.Signature).Recv(); r != nil && t.ofProgram(fn.Pkg()) {
		if i, ok := r.Type().Underlying().(*types.Interface); ok {
			return t.syncMethod(i, fn.Name()), false
		}
	}
	return false, false
}

// acquiresGiven tells if the function fn can acquire something that its caller gives, itself or in
// a function that it calls. For the caller, that is as if it did it itself.
func (t *translator) acquiresGiven(fn *types.Func) bool {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		does, known := t.depFactsOf(fn.Pkg()).acquiresGiven[funcKey(fn)]
		return does || !known
	}
	if t.acquiringGiven == nil {
		t.acquiringGiven = map[*types.Func]bool{}
		// The functions that get something that the body did not make.
		calls := map[*types.Func][]*types.Func{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return
			}
			t.acquiringGiven[fn] = t.acquiresHere(fd, true)
			b := t.newBodyFlow(fd)
			b.fresh = map[*types.Var]uint8{}
			own := map[ast.Node]bool{} // the names of the functions of calls with only own memory
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if c, ok := n.(*ast.CallExpr); ok && !slices.ContainsFunc(recvArgs(t, c), func(a ast.Expr) bool { return !b.ownSync(a) }) {
					switch f := ast.Unparen(c.Fun).(type) {
					case *ast.Ident:
						own[f] = true
					case *ast.SelectorExpr:
						own[f.Sel] = true
					}
					return true
				}
				if own[n] {
					return true
				}
				for _, g := range t.calledBy(n) {
					if g.Pkg() == t.pkg {
						calls[fn] = append(calls[fn], g)
					} else if t.acquiresGiven(g) {
						t.acquiringGiven[fn] = true
					}
				}
				return true
			})
		})
		for changed := true; changed; {
			changed = false
			for fn, gs := range calls {
				if !t.acquiringGiven[fn] && slices.ContainsFunc(gs, func(g *types.Func) bool { return t.acquiringGiven[g] }) {
					t.acquiringGiven[fn], changed = true, true
				}
			}
		}
	}
	return t.acquiringGiven[fn]
}

// ownSync tells if the value of e has nothing to acquire, or only what the body made.
func (b *bodyFlow) ownSync(e ast.Expr) bool {
	t := b.t
	ty := t.typeOf(e)
	if ty == nil {
		return false
	}
	if isNil(t.info, e) || t.info.Types[e].IsType() || !t.holdsSync(ty) && !holdsWord(ty) {
		return true
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		return true // its body is a part of this one
	case *ast.CompositeLit:
		return !slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return !b.ownSync(el)
		})
	case *ast.UnaryExpr:
		if _, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			return b.ownSync(x.X)
		}
	case *ast.CallExpr:
		return !slices.ContainsFunc(recvArgs(t, x), func(a ast.Expr) bool { return !b.ownSync(a) })
	}
	v := rootOf(t.info, e)
	return v != nil && !isGlobalVar(v) && b.isFresh(v) && !b.copiesSync()
}

// copiesSync tells if the body uses something to acquire that it got in a parameter in another way
// than to call a method of it or to compare it with nil: then each local variable can have it.
func (b *bodyFlow) copiesSync() bool {
	t := b.t
	if b.syncCopies == 0 {
		b.syncCopies = 1
		params := allParams(t.funcObj(b.fd).Type().(*types.Signature))
		var stack []ast.Node
		ast.Inspect(b.fd.Body, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			stack = append(stack, n)
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			if v, ok := t.info.Uses[id].(*types.Var); !ok || !slices.Contains(params, v) {
				return true
			}
			place, parent := t.wholePlace(stack)
			switch p := parent.(type) {
			case *ast.SelectorExpr:
				if path, _, _ := sysNamed(t.typeOf(p.X)); path == "sync" || path == "sync/atomic" {
					return true
				}
			case *ast.BinaryExpr:
				if isNil(t.info, p.X) || isNil(t.info, p.Y) {
					return true
				}
			}
			if ty := t.typeOf(place); ty == nil || t.holdsSync(ty) || holdsWord(ty) {
				b.syncCopies = 2
			}
			return true
		})
	}
	return b.syncCopies == 2
}

// wholePlace gives the place around the identifier at the end of the stack, such as v.a[i].b, and
// the node that uses it.
func (t *translator) wholePlace(stack []ast.Node) (place ast.Expr, parent ast.Node) {
	i := len(stack) - 1
	place = stack[i].(ast.Expr)
	for ; i > 0; i-- {
		switch p := stack[i-1].(type) {
		case *ast.SelectorExpr:
			if p.X == place && (t.info.Selections[p] == nil || t.info.Selections[p].Kind() != types.FieldVal) {
				return place, p
			}
			place = p
		case *ast.IndexExpr:
			if p.X != place {
				return place, p
			}
			place = p
		case *ast.ParenExpr, *ast.StarExpr:
			place = p.(ast.Expr)
		default:
			return place, p
		}
	}
	return place, nil
}

// holdsWord tells if the type has a pointer that a function of sync/atomic takes.
func holdsWord(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			switch u := p.Elem().Underlying().(type) {
			case *types.Basic:
				found = found || u.Info()&types.IsInteger != 0 || u.Kind() == types.UnsafePointer
			case *types.Pointer:
				found = true
			}
		}
	})
	return found
}
