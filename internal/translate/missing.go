package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"net/url"
)

// The open GitHub issues that add a construct or a standard library model.
const (
	issueTranche1 = 39 // fmt.Sprintf, strings.Contains, strconv.Atoi, …
	issueErrors   = 40 // errors.Is, errors.As, errors.Join, %w
	issueTranche3 = 41 // other strings and strconv functions
	issueSortEtc  = 42 // sort, slices, maps and cmp without function values
	issueBytes    = 43 // bytes
	issueTranche6 = 44 // unicode/utf8, unicode, math/bits, path
	issueClosures = 45 // closures and function values
)

const (
	issuesURL  = "https://github.com/kitproj/go2lean/issues"
	upgradeCmd = "go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest"
)

// modelIssues gives the open issue that adds the model of a standard library
// function ("strings.Replace") or of all the functions of a package
// ("unicode"). A function that takes a function value is in issueClosures.
var modelIssues = map[string]int{
	"fmt.Sprintf": issueTranche1, "fmt.Sprint": issueTranche1,
	"strings.Join": issueTranche1, "strings.TrimSpace": issueTranche1,
	"strings.Contains": issueTranche1, "strings.ToLower": issueTranche1,
	"strings.HasSuffix": issueTranche1, "strings.TrimPrefix": issueTranche1,
	"strings.TrimSuffix": issueTranche1, "strconv.Itoa": issueTranche1,
	"strconv.ParseInt": issueTranche1, "strconv.Atoi": issueTranche1,

	"errors": issueErrors,

	"strings.Replace": issueTranche3, "strings.ReplaceAll": issueTranche3,
	"strings.SplitN": issueTranche3, "strings.EqualFold": issueTranche3,
	"strings.Fields": issueTranche3, "strings.Repeat": issueTranche3,
	"strings.LastIndex": issueTranche3, "strings.IndexByte": issueTranche3,
	"strings.Count": issueTranche3, "strings.ToUpper": issueTranche3,
	"strings.Trim": issueTranche3, "strings.TrimLeft": issueTranche3,
	"strings.TrimRight": issueTranche3, "strconv.FormatInt": issueTranche3,
	"strconv.FormatUint": issueTranche3, "strconv.ParseBool": issueTranche3,
	"strconv.FormatBool": issueTranche3, "strconv.Quote": issueTranche3,

	"sort.Strings": issueSortEtc, "slices.Contains": issueSortEtc,
	"slices.Clone": issueSortEtc, "slices.Sort": issueSortEtc,
	"slices.Equal": issueSortEtc, "slices.Index": issueSortEtc,
	"slices.Reverse": issueSortEtc, "slices.Insert": issueSortEtc,
	"slices.Delete": issueSortEtc, "maps.Clone": issueSortEtc,
	"maps.Copy": issueSortEtc, "cmp.Compare": issueSortEtc, "cmp.Or": issueSortEtc,

	"bytes.Equal": issueBytes, "bytes.TrimSpace": issueBytes,
	"bytes.IndexByte": issueBytes, "bytes.HasPrefix": issueBytes,
	"bytes.HasSuffix": issueBytes, "bytes.Compare": issueBytes,
	"bytes.Index": issueBytes, "bytes.Split": issueBytes,
	"bytes.Join": issueBytes, "bytes.Repeat": issueBytes,

	"unicode/utf8": issueTranche6, "unicode": issueTranche6,
	"math/bits": issueTranche6, "path": issueTranche6,

	"sort.Sort": issueClosures,
}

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
	return t.errorf(n.Pos(), "unsupported: %s\n    Upgrade go2lean: %s. If it is still unsupported, %s", what, upgradeCmd, next)
}

// unsupportedCall records the error for a call that the translator cannot
// translate: a call of a standard library function with no model, of a
// function value, or of a method of an interface of another package.
func (t *translator) unsupportedCall(c *ast.CallExpr) string {
	fn := t.callee(c)
	switch {
	case fn == nil:
		return t.unsupportedIn(c, "calls of function values", issueClosures)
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
	next := fmt.Sprintf("add a 👍 to its issue: %s/%d", issuesURL, issue)
	if issue == 0 {
		next = fmt.Sprintf("search for its issue: %s?q=%s, or open one: %s/new?title=%s",
			issuesURL, url.QueryEscape(name), issuesURL, url.QueryEscape("Model for "+name))
	}
	version := t.opts.Version
	if version == "" {
		version = "dev"
	}
	return t.errorf(c.Pos(), "%s has no model in go2lean %s\n    Upgrade go2lean: %s. If it is still missing, %s", name, version, upgradeCmd, next)
}
