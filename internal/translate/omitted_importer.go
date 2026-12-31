package translate

import (
	"errors"
	"go/ast"
	"go/types"
	"path/filepath"
	"slices"
	"strings"
)

// Nodes that another package of the module shares (issue #1532).
//
// A package that imports the checked one can put a slice in a //lean:heap node of it, give the
// node to it, and then give it the same slice as an argument: k.Set(&k.Node{B: b}); k.F(b). The
// code of the checked package is right, and no contract holds for such a caller. Where go2lean
// can see the caller, it is an error, as in the package itself (sharedNode). A caller out of
// the module is an assumption (docs/trust.md).

// checkImporterNodes rejects the variables nodeVars, which change and can reach a node, if a
// package of the module that imports this one gives a node of it memory that is not new.
func (t *translator) checkImporterNodes(nodeVars []*ast.Ident, vars map[types.Object]*ast.ValueSpec) {
	nodeVars = slices.DeleteFunc(slices.Clone(nodeVars), func(id *ast.Ident) bool {
		o := t.info.Defs[id]
		return t.stateRejected[vars[o]] || !t.reachesContainer(o.Type())
	})
	if len(nodeVars) == 0 {
		return
	}
	for _, dir := range t.importersInModule() {
		at := t.importerShares(dir)
		if at == "" {
			continue
		}
		for _, id := range nodeVars {
			vs := vars[t.info.Defs[id]]
			if t.stateRejected[vs] {
				continue
			}
			what := "the package-level variable " + id.Name + ", which can reach a //lean:heap node that shares memory with another package"
			t.unsupportedFix(vs, what, what+": "+at+", and the model, which does not have that package, would not see a change through the other name (issue #1532)",
				"Give the node a copy there: slices.Clone(x) or maps.Clone(x).")
			t.stateRejected[vs] = true
		}
		return
	}
}

// reachesContainer tells if a value of the type can reach a node with a slice, a map or a
// pointer in it, which other code can have too.
func (t *translator) reachesContainer(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if n := heapNamed(ty); n != nil {
			if st, ok := n.Underlying().(*types.Struct); ok {
				for f := range st.Fields() {
					found = found || mayShare(f.Type())
				}
			}
		}
	})
	return found
}

// importersInModule gives the directories of the packages of the module that import this one,
// directly or not.
func (t *translator) importersInModule() []string {
	if t.opts.Dir == "" || t.opts.source {
		return nil
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return nil
	}
	files, fset := t.moduleFiles(root)
	inModule := map[string]bool{}
	for _, f := range files {
		inModule[realPath(filepath.Dir(fset.PositionFor(f.Pos(), false).Filename))] = true
	}
	own := realPath(t.opts.Dir)
	_, importers := t.moduleGraph(root)
	var out []string
	for dir := range reachNodes(map[string]bool{own: true}, importers) {
		if dir != own && inModule[dir] {
			out = append(out, dir)
		}
	}
	slices.Sort(out)
	return out
}

// lookAtImporter gives the package in dir and its name for a message, or why go2lean cannot read
// it. Both are nil and "" if it is not in this build.
func (t *translator) lookAtImporter(dir string) (it *translator, name, why string) {
	name = dir
	if rel, err := filepath.Rel(realPath(moduleRoot(t.opts.Dir)), dir); err == nil {
		name = "./" + filepath.ToSlash(rel)
	}
	if im := t.importerLooks[dir]; im != nil {
		return im, name, ""
	}
	// With no session, the package has types of its own, so the marks are only for this look.
	srcs, opts, err := Load(dir, Options{Version: t.opts.Version, Imported: true})
	if err == nil {
		it, err = check(srcs, opts)
	}
	switch {
	case errors.Is(err, ErrNoGoFiles):
		return nil, name, ""
	case err != nil:
		why, _, _ = strings.Cut(err.Error(), "\n")
		return nil, name, "go2lean cannot read the package in " + name + ", which imports this one (" + why + ")"
	}
	if t.importerLooks == nil {
		t.importerLooks = map[string]*translator{}
	}
	t.importerLooks[dir] = it
	return it, name, ""
}

// importerShares says where the package in dir gives a node of this package memory that is not
// new, or gives "".
func (t *translator) importerShares(dir string) string {
	it, name, why := t.lookAtImporter(dir)
	if it == nil {
		return why
	}
	path := t.opts.sourcePkgPath
	it.markNodesOf(t.pkg, path)
	at := ""
	look := func(fd *ast.FuncDecl, _ *types.Func) {
		if at != "" || fd == nil || fd.Body == nil || !it.namesNodeOf(fd.Body, path) {
			return
		}
		if n := it.sharedNode(fd, path); n != nil {
			at = fd.Name.Name + " at " + it.filePos(n.Pos()) + ", in the package in " + name + ", gives a slice, a map or the address of a place of a node a second name"
		}
	}
	it.eachFunc(look)
	look(it.varCode(), nil)
	return at
}

// markNodesOf marks the types of the import path that are nodes in p, the same package.
func (t *translator) markNodesOf(p *types.Package, path string) {
	marked := slices.Clone(t.markedTypes())
	for _, q := range t.importsOf(t.pkg) {
		if q.Path() != path {
			continue
		}
		for _, name := range p.Scope().Names() {
			if tn, ok := p.Scope().Lookup(name).(*types.TypeName); ok && heapNamed(tn.Type()) != nil {
				if o, ok := q.Scope().Lookup(name).(*types.TypeName); ok {
					heapMarked.Store(o, true)
					marked = append(marked, o)
				}
			}
		}
	}
	t.marked = &marked
}

// namesNodeOf tells if an expression in the body has a type that can reach a node with a type
// of the package path.
func (t *translator) namesNodeOf(body ast.Node, path string) (found bool) {
	ast.Inspect(body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && !found && t.typeOf(e) != nil {
			typesIn(t.typeOf(e), func(ty types.Type) {
				h := heapNamed(ty)
				found = found || h != nil && h.Obj().Pkg() != nil && h.Obj().Pkg().Path() == path
			})
		}
		return !found
	})
	return found
}

// importerTexts says where a package of the module that imports this one makes a string of shared
// memory with unsafe that this package can get, or gives "" (see omitted_text.go).
func (t *translator) importerTexts() string {
	for _, dir := range t.importersInModule() {
		it, name, why := t.lookAtImporter(dir)
		if it == nil {
			if why != "" {
				return why
			}
			continue
		}
		if at := it.sharedTexts().lost; at != nil && it.givesTextTo(t.opts.sourcePkgPath) {
			return "the package in " + name + ", which imports this one, makes such a string at " + it.filePos(at.Pos())
		}
	}
	return ""
}

// givesTextTo tells if the code of the package names something that can take a string to the
// package path: a function with a string in a parameter, a variable or a field, of that package
// or of one that imports it.
func (t *translator) givesTextTo(path string) bool {
	to := map[*types.Package]bool{}
	takes := func(p *types.Package) bool {
		if p == nil || p == t.pkg {
			return false
		}
		if _, ok := to[p]; !ok {
			to[p] = p.Path() == path || slices.ContainsFunc(t.importsOf(p), func(q *types.Package) bool { return q.Path() == path })
		}
		return to[p]
	}
	for _, o := range t.info.Uses {
		switch o := o.(type) {
		case *types.Var:
			if takes(o.Pkg()) && holdsText(o.Type()) {
				return true
			}
		case *types.Func:
			if takes(o.Pkg()) && holdsText(o.Signature().Params()) {
				return true
			}
		}
	}
	return false
}
