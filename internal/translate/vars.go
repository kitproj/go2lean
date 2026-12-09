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
// with the value errors.New("…") is a sentinel error (see errors.go). Other
// package-level variables are shared state, which the model does not have.
func (t *translator) pkgVars(decls []*ast.GenDecl, funcs []*ast.FuncDecl) []*ast.ValueSpec {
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
			ok := len(vs.Values) == len(vs.Names) || (len(vs.Values) == 0 && allMutexes(t, vs))
			for i, n := range vs.Names {
				obj := t.info.Defs[n]
				if !ok || written[obj] || (len(vs.Values) > 0 && hasCall(t.info, vs.Values[i]) && !isSentinelInit(t.info, vs.Values[i])) {
					ok = false
				}
			}
			if !ok {
				t.unsupportedIn(vs, "package-level variables that a function changes, or with no value or a call in the value", issueLanguage)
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
		if len(vs.Values) == 0 {
			// var mu sync.Mutex: the zero value, with no state (see sys.go).
			fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\ndef %s : %s := {}\n", n.Name, leanName(n.Name), t.leanType(obj.Type(), n))
			continue
		}
		if t.sentinels[obj] {
			// A sentinel: its identity is its import path and name.
			msg := ast.Unparen(vs.Values[i]).(*ast.CallExpr).Args[0]
			fmt.Fprintf(&b, "/-- `var %s = errors.New(…)` (no function changes it): a sentinel error. -/\n", n.Name)
			fmt.Fprintf(&b, "@[go_simp] def %s : Option Go2Lean.Err :=\n  errorsSentinel %q %s\n", leanName(n.Name), t.sentinelID(obj), atom(f.value(msg)))
			continue
		}
		if a, ok := obj.Type().Underlying().(*types.Array); ok && a.Len() > 32 {
			// The proof of the length of a long literal is deep.
			b.WriteString("set_option maxRecDepth 20000 in\n")
		}
		fmt.Fprintf(&b, "/-- `var %s` (no function changes it) -/\n", n.Name)
		fmt.Fprintf(&b, "def %s : %s :=\n  %s\n", leanName(n.Name), t.leanType(obj.Type(), n), strip(f.valueAs(vs.Values[i], obj.Type())))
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
