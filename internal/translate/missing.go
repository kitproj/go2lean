package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"net/url"
	"strings"
)

// The open GitHub issues that add a construct or a standard library model.
const (
	issueErrors   = 40 // the parts of errors.Is, errors.As and error types that stay
	issueClosures = 45 // closures and function values
	issueLanguage = 61 // the language constructs that stay: package-level variables that change, == nil on a slice or a function
	issueInit     = 69 // init functions that do more than give package-level variables a value
)

const (
	issuesURL  = "https://github.com/kitproj/go2lean/issues"
	upgradeCmd = "go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest"
)

// modelIssues gives the open issue that adds the model of a standard library
// function ("sort.Strings") or of all the functions of a package
// ("unicode"). A function that takes a function value is in issueClosures.
var modelIssues = map[string]int{}

// unsupported records an error for a Go construct that the translator does
// not support yet, with the steps for the user.
func (t *translator) unsupported(n ast.Node, what string) string {
	return t.unsupportedIn(n, what, 0)
}

// unsupportedIn is unsupported for a construct that an open issue adds. If
// issue is 0, no issue adds it yet.
func (t *translator) unsupportedIn(n ast.Node, what string, issue int) string {
	next := "search for an issue or open one: " + issuesURL
	if issue != 0 {
		next = fmt.Sprintf("add a 👍 to its issue: %s/%d", issuesURL, issue)
	}
	return t.record(&Error{Pos: t.fset.Position(n.Pos()), Kind: Unsupported, Name: what, Issue: issue,
		Msg: fmt.Sprintf("unsupported: %s\n    Upgrade go2lean: %s. If it is still unsupported, %s", what, upgradeCmd, next)})
}

// unsupportedFix records an unsupported construct that the user can change
// now. The message gives the fix, not the upgrade, because a newer go2lean
// does not add the construct. what groups the error in go2lean needs, and
// detail names the code in the message.
func (t *translator) unsupportedFix(n ast.Node, what, detail, fix string) string {
	return t.record(&Error{Pos: t.fset.Position(n.Pos()), Kind: Unsupported, Name: what,
		Msg: fmt.Sprintf("unsupported: %s\n    %s", detail, fix)})
}

// unsupportedCall records the error for a call that the translator cannot
// translate: a call of a standard library function with no model, of a
// function value, or of a method of an interface of another package.
func (t *translator) unsupportedCall(c *ast.CallExpr) string {
	fn := t.callee(c)
	switch {
	case fn == nil:
		return t.unsupported(c, "this call of a function value (go2lean translates a call of a variable, of a function literal and of the result of a call)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "sync/atomic":
		return t.unsupported(c, "this call of sync/atomic (the models have Load, Store, Add, Swap and CompareAndSwap of atomic.Int32, Int64, Uint32, Uint64 and Bool as a variable or a field, and of the functions of sync/atomic with &x as the first argument: not a pointer, atomic.Value or atomic.Pointer)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "flag" && strings.HasSuffix(fn.Name(), "Var") && fn.Type().(*types.Signature).Recv() == nil:
		return t.unsupported(c, "this call of flag."+fn.Name()+" (the first argument must be &x, where x is a variable or a field: a pointer variable would need a pointer to a variable)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "sync" && fn.Name() == "Do":
		return t.unsupported(c, "sync.Once.Do through a pointer (the model has Do on a sync.Once variable or field)")
	case fn.Pkg() != nil && fn.Pkg().Path() == "sync" && t.isSyncMapCall(c):
		return t.unsupported(c, "this call of sync.Map (the models have Load, Store, LoadOrStore, LoadAndDelete and Delete of a sync.Map variable or field: not through a pointer, and not Range, Swap, CompareAndSwap or Clear)")
	case fn.Pkg() != nil && fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()):
		return t.noModel(c, fn)
	default:
		return t.unsupported(c, "calls of methods of interfaces of other packages")
	}
}

// callee gives the function or method that c calls, or nil for a function
// value.
func (t *translator) callee(c *ast.CallExpr) *types.Func {
	fun := ast.Unparen(c.Fun)
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		fun = ix.X
	case *ast.IndexListExpr:
		fun = ix.X
	}
	var obj types.Object
	switch fun := fun.(type) {
	case *ast.Ident:
		obj = t.info.Uses[fun]
	case *ast.SelectorExpr:
		if sel, ok := t.info.Selections[fun]; ok {
			if sel.Kind() != types.MethodVal {
				return nil
			}
			obj = sel.Obj()
		} else {
			obj = t.info.Uses[fun.Sel]
		}
	}
	fn, _ := obj.(*types.Func)
	return fn
}

// noModel records the error for a call of a standard library function that
// has no model, with the steps for the user.
func (t *translator) noModel(c *ast.CallExpr, fn *types.Func) string {
	name := fn.Pkg().Path() + "."
	sig := fn.Type().(*types.Signature)
	if r := sig.Recv(); r != nil {
		rt := r.Type()
		if p, ok := rt.(*types.Pointer); ok {
			rt = p.Elem()
		}
		if n, ok := rt.(*types.Named); ok {
			name += n.Obj().Name() + "."
		}
	}
	name += fn.Name()
	issue := modelIssues[name]
	if issue == 0 && sig.Recv() == nil {
		issue = modelIssues[fn.Pkg().Path()]
	}
	for i := 0; i < sig.Params().Len(); i++ {
		if _, ok := sig.Params().At(i).Type().Underlying().(*types.Signature); ok {
			issue = issueClosures
		}
	}
	next := fmt.Sprintf("add a 👍 to its issue: %s", IssueURL(issue))
	if issue == 0 {
		next = fmt.Sprintf("search for its issue: %s, or open one: %s", SearchURL(name), NewIssueURL(name))
	}
	version := t.opts.Version
	if version == "" {
		version = "dev"
	}
	return t.record(&Error{Pos: t.fset.Position(c.Pos()), Kind: NoModel, Name: name, Issue: issue,
		Msg: fmt.Sprintf("%s has no model in go2lean %s\n    Until it has one, wrap the call in a function with //lean:trusted and a contract that states what it returns.\n    Upgrade go2lean: %s. If it is still missing, %s", name, version, upgradeCmd, next)})
}

// IssueURL gives the address of a GitHub issue of go2lean.
func IssueURL(issue int) string {
	return fmt.Sprintf("%s/%d", issuesURL, issue)
}

// SearchURL gives the address that searches the issues for the model of a
// library function.
func SearchURL(name string) string {
	return issuesURL + "?q=" + url.QueryEscape(name)
}

// NewIssueURL gives the address that opens an issue for the model of a
// library function.
func NewIssueURL(name string) string {
	return issuesURL + "/new?title=" + url.QueryEscape("Model for "+name)
}

// isSyncMapCall tells if a call is a method of sync.Map or of a pointer to it.
func (t *translator) isSyncMapCall(c *ast.CallExpr) bool {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	tv, ok := t.info.Types[sel.X]
	if !ok {
		return false
	}
	path, name, _ := sysNamed(tv.Type)
	return path == "sync" && name == "Map"
}
