package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// pkgVars checks the package-level variables. A variable that no function
// changes, with an initial value that has no call, is a constant in the
// model: a Lean definition. Lookup tables are the usual case. A variable
// with the value errors.New("…") is a sentinel error (see errors.go). A
// variable that an init function gives a value (see initAssignments) is a
// constant too. Other package-level variables are shared state, which the
// model does not have.
func (t *translator) pkgVars(decls []*ast.GenDecl, funcs []*ast.FuncDecl, inits []*ast.FuncDecl) []*ast.ValueSpec {
	t.initValues = t.initAssignments(inits)
	written := map[types.Object]bool{}
	root := func(e ast.Expr) types.Object {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				return t.info.Uses[x]
			case *ast.SelectorExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			case *ast.SliceExpr:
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
	for _, fd := range funcs {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					written[root(l)] = true
				}
			case *ast.IncDecStmt:
				written[root(n.X)] = true
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					written[root(n.X)] = true
				}
			case *ast.RangeStmt:
				if n.Key != nil {
					written[root(n.Key)] = true
				}
				if n.Value != nil {
					written[root(n.Value)] = true
				}
			case *ast.CallExpr:
				for _, a := range t.inoutArgs(n) {
					written[root(a)] = true
				}
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && id.Name == "delete" && len(n.Args) > 0 {
					written[root(n.Args[0])] = true
				}
			}
			return true
		})
	}
	var out []*ast.ValueSpec
	t.pkgVarNames = map[types.Object]string{}
	t.sentinels = map[types.Object]bool{}
	for _, d := range decls {
		for _, s := range d.Specs {
			vs := s.(*ast.ValueSpec)
			ok := len(vs.Values) == len(vs.Names) || (len(vs.Values) == 0 && (allMutexes(t, vs) || allInitialized(t, vs)))
			for i, n := range vs.Names {
				obj := t.info.Defs[n]
				if !ok || written[obj] || (len(vs.Values) > 0 && hasCall(t.info, vs.Values[i]) && !isSentinelInit(t.info, vs.Values[i]) && !isReplacerInit(t.info, vs.Values[i])) {
					ok = false
				}
			}
			if len(vs.Values) > 0 && anyInitialized(t, vs) {
				t.unsupportedIn(vs, "a package-level variable with a value that an init function also gives", issueInit)
				continue
			}
			if !ok {
				t.unsupportedIn(vs, "package-level variables that a function changes, or with no value or a call in the value", issueLanguage)
				continue
			}
			if refersTo(t.info, vs.Values, t.initValues) {
				t.unsupportedIn(vs, "a package-level variable whose value reads a variable that an init function gives (Go gives it the value before init runs)", issueInit)
				continue
			}
			for i, n := range vs.Names {
				t.pkgVarNames[t.info.Defs[n]] = leanName(n.Name)
				if len(vs.Values) > 0 && isSentinelInit(t.info, vs.Values[i]) {
					t.sentinels[t.info.Defs[n]] = true
				}
			}
			out = append(out, vs)
		}
	}
	return out
}

// pkgVarDecl translates a package-level variable that no function changes.
func (t *translator) pkgVarDecl(vs *ast.ValueSpec) string {
	f := &funcCtx{t: t, names: map[types.Object]string{}, usedNames: map[string]bool{}, mut: map[types.Object]bool{}, pure: true}
	var b strings.Builder
	for i, n := range vs.Names {
		obj := t.info.Defs[n]
		value, set := t.initValues[obj]
		if len(vs.Values) > 0 {
			value, set = vs.Values[i], true
		}
		if !set {
			// var mu sync.Mutex: the zero value, with no state (see sys.go).
			fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\ndef %s : %s := {}\n", n.Name, leanName(n.Name), t.leanType(obj.Type(), n))
			continue
		}
		if t.sentinels[obj] {
			// A sentinel: its identity is its import path and name.
			msg := ast.Unparen(value).(*ast.CallExpr).Args[0]
			fmt.Fprintf(&b, "/-- `var %s = errors.New(…)` (no function changes it): a sentinel error. -/\n", n.Name)
			fmt.Fprintf(&b, "@[go_simp] def %s : Option Go2Lean.Err :=\n  errorsSentinel %q %s\n", leanName(n.Name), t.sentinelID(obj), atom(f.value(msg)))
			continue
		}
		if isReplacerInit(t.info, value) {
			// strings.NewReplacer with an even number of arguments: it does
			// not panic, so its value is a definition.
			var args []string
			for _, a := range ast.Unparen(value).(*ast.CallExpr).Args {
				args = append(args, f.valueAs(a, types.Typ[types.String]))
			}
			fmt.Fprintf(&b, "/-- `var %s = strings.NewReplacer(…)` (no function changes it) -/\n", n.Name)
			fmt.Fprintf(&b, "@[go_simp] def %s : %s :=\n  some (Strings.replacerOf [%s])\n", leanName(n.Name), t.leanType(obj.Type(), n), strings.Join(args, ", "))
			continue
		}
		if a, ok := obj.Type().Underlying().(*types.Array); ok && a.Len() > 32 {
			// The proof of the length of a long literal is deep.
			b.WriteString("set_option maxRecDepth 20000 in\n")
		}
		fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\n", n.Name)
		fmt.Fprintf(&b, "def %s : %s :=\n  %s\n", leanName(n.Name), t.leanType(obj.Type(), n), strip(f.valueAs(value, obj.Type())))
		if a, ok := obj.Type().Underlying().(*types.Array); ok {
			// The proofs use the size of a table, for example for an index.
			if a.Len() > 32 {
				b.WriteString("\nset_option maxRecDepth 20000 in")
			}
			fmt.Fprintf(&b, "\n@[go_simp] theorem %s.size_eq : %s.data.size = %d := rfl\n", leanName(n.Name), leanName(n.Name), a.Len())
		}
	}
	return b.String()
}

// isReplacerInit tells if e is strings.NewReplacer with an even number of
// arguments, none of them with a call and no args...: the value of a
// package-level variable, which cannot panic.
func isReplacerInit(info *types.Info, e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || !isPkgFunc(info, c, "strings", "NewReplacer") || c.Ellipsis.IsValid() || len(c.Args)%2 != 0 {
		return false
	}
	for _, a := range c.Args {
		if hasCall(info, a) {
			return false
		}
	}
	return true
}

// initAssignments gives the value that each init function gives a package
// variable. An init function is permitted only if its body is a list of
// assignments `v = e` to package variables of the package, where e has no
// call and reads no variable that an init function gives (each variable is
// given by one assignment). The variable is then a constant, as a lookup
// table is. Other init functions are an error.
func (t *translator) initAssignments(inits []*ast.FuncDecl) map[types.Object]ast.Expr {
	type assign struct {
		stmt ast.Stmt
		obj  types.Object
		rhs  ast.Expr
	}
	var list []assign
	vals := map[types.Object]ast.Expr{}
	for _, fd := range inits {
		for _, s := range fd.Body.List {
			as, ok := s.(*ast.AssignStmt)
			if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
				t.unsupportedIn(s, "an init function with a statement other than an assignment of a package variable", issueInit)
				continue
			}
			v, ok := t.info.Uses[identOf(as.Lhs[0])].(*types.Var)
			if !ok || v.Parent() != t.pkg.Scope() {
				t.unsupportedIn(s, "an init function that assigns something other than a package variable of the package", issueInit)
				continue
			}
			if hasCall(t.info, as.Rhs[0]) {
				t.unsupportedIn(s, "an init function whose value has a call", issueInit)
				continue
			}
			if _, dup := vals[v]; dup {
				t.unsupportedIn(s, "a package variable that two statements of init functions assign", issueInit)
				delete(vals, v)
				continue
			}
			vals[v] = as.Rhs[0]
			list = append(list, assign{stmt: s, obj: v, rhs: as.Rhs[0]})
		}
	}
	for _, a := range list {
		if refersTo(t.info, []ast.Expr{a.rhs}, vals) {
			t.unsupportedIn(a.stmt, "an init function whose value reads a variable that an init function gives", issueInit)
			delete(vals, a.obj)
		}
	}
	return vals
}

// refersTo tells if an expression of es names a variable of vars.
func refersTo(info *types.Info, es []ast.Expr, vars map[types.Object]ast.Expr) bool {
	found := false
	for _, e := range es {
		ast.Inspect(e, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if _, set := vars[info.Uses[id]]; set {
					found = true
				}
			}
			return !found
		})
	}
	return found
}

// anyInitialized tells if a variable of a declaration is given a value by
// an init function.
func anyInitialized(t *translator, vs *ast.ValueSpec) bool {
	for _, n := range vs.Names {
		if _, set := t.initValues[t.info.Defs[n]]; set {
			return true
		}
	}
	return false
}

// allInitialized tells if each variable of a declaration with no value is
// given a value by an init function.
func allInitialized(t *translator, vs *ast.ValueSpec) bool {
	for _, n := range vs.Names {
		if _, set := t.initValues[t.info.Defs[n]]; !set {
			return false
		}
	}
	return true
}

// allMutexes tells if each variable of a declaration with no value is a
// sync.Mutex or a sync.RWMutex: the zero value is the model of it.
func allMutexes(t *translator, vs *ast.ValueSpec) bool {
	for _, n := range vs.Names {
		l, ok := sysType(t.info.Defs[n].Type())
		if !ok || (l != "Go2Lean.Mutex" && l != "Go2Lean.RWMutex") {
			return false
		}
	}
	return true
}
