package translate

import (
	"bytes"
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// A string or a node that goes to the checked package through a third one (issue #1775).
//
// A package h can keep a value in a variable, and it need not know the checked package k. One
// package puts a string that unsafe made of a slice in it, and left-out code of k takes it from
// there: textPutIn looks at the packages that import h. Or one puts two //lean:heap nodes in any
// variables of h, and code that does not name the node copies one to the other with reflect:
// hidesNode finds the place that stores the node where its type does not show.

// stdGivesText has the functions of the standard library that give a string that other code put in
// it, with the functions and the variables that take one. The others make a new string, or give one
// of an argument. A variable of the library needs no list: see stdTextPut.
var stdGivesText = map[string][]string{
	"log.Prefix":                   {"log.SetPrefix", "log.Default"},
	"log.Writer":                   {"log.SetOutput", "log.Default"},
	"log.Default":                  {"log.SetPrefix", "log.SetOutput", "log.Default"},
	"log/slog.Default":             {"log/slog.SetDefault"},
	"expvar.Get":                   stdExpvar,
	"expvar.Do":                    stdExpvar,
	"flag.Lookup":                  stdFlags,
	"flag.Visit":                   stdFlags,
	"flag.VisitAll":                stdFlags,
	"flag.Arg":                     {"os.Args", "flag.CommandLine"},
	"flag.Args":                    {"os.Args", "flag.CommandLine"},
	"mime.TypeByExtension":         {"mime.AddExtensionType"},
	"mime.ExtensionsByType":        {"mime.AddExtensionType"},
	"database/sql.Drivers":         {"database/sql.Register"},
	"runtime/pprof.Lookup":         {"runtime/pprof.NewProfile"},
	"runtime/pprof.Profiles":       {"runtime/pprof.NewProfile"},
	"image.Decode":                 {"image.RegisterFormat"},
	"image.DecodeConfig":           {"image.RegisterFormat"},
	"(time.Time).Zone":             {"time.Local"},
	"(time.Time).String":           {"time.Local"},
	"(time.Time).Format":           {"time.Local"},
	"(time.Time).AppendFormat":     {"time.Local"},
	"(time.Time).Location":         {"time.Local"},
	"(*time.Location).String":      {"time.Local"},
	"(*net/http.ServeMux).Handler": stdMux,
	"net/http.DefaultServeMux":     stdMux,
	"flag.CommandLine":             append([]string{"os.Args"}, stdFlags...),
}

var (
	stdExpvar = []string{"expvar.Publish", "expvar.NewString", "expvar.NewMap", "expvar.NewInt", "expvar.NewFloat", "expvar.Get", "expvar.Do"}
	stdFlags  = []string{"flag.CommandLine", "flag.Var", "flag.TextVar", "flag.Func", "flag.BoolFunc", "flag.String", "flag.StringVar", "flag.Bool", "flag.BoolVar", "flag.Int", "flag.IntVar", "flag.Int64", "flag.Int64Var", "flag.Uint", "flag.UintVar", "flag.Uint64", "flag.Uint64Var", "flag.Float64", "flag.Float64Var", "flag.Duration", "flag.DurationVar", "flag.Set", "os.Args"}
	stdMux    = []string{"net/http.Handle", "net/http.HandleFunc", "net/http.DefaultServeMux"}
)

// stdKeepsValue has the functions of the standard library that keep a value where other code finds
// it, and not in an argument or in the receiver, which hidesInCall sees.
var stdKeepsValue = map[string]bool{
	"flag.Var": true, "flag.TextVar": true, "flag.Func": true, "flag.BoolFunc": true, "log.SetOutput": true, "log/slog.SetDefault": true,
	"net/http.Handle": true, "net/http.HandleFunc": true, "database/sql.Register": true, "encoding/gob.Register": true, "encoding/gob.RegisterName": true,
	"runtime/pprof.NewProfile": true, "time.AfterFunc": true, "expvar.Publish": true, "runtime.SetFinalizer": true, "runtime.AddCleanup": true,
	"image.RegisterFormat": true,
}

// stdKey names an object of the standard library: log.Prefix, or (time.Time).Zone.
func stdKey(o types.Object) string {
	if fn, ok := o.(*types.Func); ok {
		return fn.FullName()
	}
	return o.Pkg().Path() + "." + o.Name()
}

// stdHasText tells if o is a variable of the standard library that can hold a string, or a function
// of stdGivesText.
func stdHasText(o types.Object) bool {
	if o == nil || o.Pkg() == nil || !isStdPath(o.Pkg().Path()) {
		return false
	}
	if v, ok := o.(*types.Var); ok && isGlobalVar(v) && holdsText(v.Type()) {
		return true
	}
	return stdGivesText[stdKey(o)] != nil
}

// textPutIn says where a package of the module, other than this one, puts a string that shares
// memory in the package p, or gives "".
func (t *translator) textPutIn(p *types.Package) string { return t.textPutInPath(p.Path()) }

// textPutInPath is textPutIn for the package with an import path.
func (t *translator) textPutInPath(path string) string {
	return t.textPutBy(func(g *importerGraph) map[string]bool {
		dir := g.dirs[path]
		if dir == "" {
			dir = path
		}
		out := reachNodes(map[string]bool{dir: true}, g.importers)
		delete(out, dir)
		return out
	},
		func(it *translator, holds func(types.Type) bool) bool { return it.givesTextTo(path, holds) })
}

// textIn tells if the package p, or one that it imports, can have a string that shares memory which
// another package of the module put there, or can get one from the standard library. facts is the
// translator of a package that imports p.
func (t *translator) textIn(p *types.Package, facts *translator) bool {
	if in, ok := t.textsIn[p.Path()]; ok {
		return in
	}
	if t.textsIn == nil {
		t.textsIn = map[string]bool{}
	}
	t.textsIn[p.Path()] = false // for a cycle, which Go does not have
	in := slices.ContainsFunc(append([]*types.Package{p}, facts.importsOf(p)...), func(q *types.Package) bool {
		if q.Path() == t.opts.sourcePkgPath || isStdPath(q.Path()) {
			return false
		}
		return t.textPutIn(q) != "" || t.textMade() && slices.ContainsFunc(facts.depFactsOf(q).stdTexts, func(key string) bool { return t.stdTextPut(key) != "" })
	})
	t.textsIn[p.Path()] = in
	return in
}

// stdTexts gives the objects of stdHasText that the code of the package names, as stdKey.
func (t *translator) stdTexts() []string {
	out := map[string]bool{}
	for _, o := range t.info.Uses {
		if stdHasText(o) {
			out[stdKey(o)] = true
		}
	}
	return slices.Sorted(maps.Keys(out))
}

// stdTextPut is textPutIn for the object of the standard library (stdHasText) with a key of stdKey:
// any package can put the string there. It can write each variable. For a function, stdGivesText
// says what puts one. A package that writes it can make such a string, or a third one gives it: after
// g.Set(s), for func Set(s string) { log.SetPrefix(s) }.
// It looks only at the types of a package that can have such a string, and not where its strings
// come from: a module can have many that name os.Args, and the whole look takes a second or more.
func (t *translator) stdTextPut(key string) string {
	if t.opts.Dir == "" || t.opts.source || t.opts.looks.off {
		return ""
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return ""
	}
	if why, ok := t.stdPut[key]; ok {
		return why
	}
	if t.stdPut == nil {
		t.stdPut = map[string]string{}
	}
	t.stdPut[key] = ""
	t.stdPut[key] = t.findStdTextPut(root, key)
	return t.stdPut[key]
}

func (t *translator) findStdTextPut(root, key string) string {
	// A key that is no function of the list is a variable.
	puts := append(slices.Clone(stdGivesText[key]), key)
	g, own := t.importerGraphOf(root), realPath(t.opts.Dir)
	makers := t.textMakersOf(g)
	if len(makers) == 0 {
		return ""
	}
	paths := map[string]string{}
	for path, dir := range g.dirs {
		paths[dir] = path
	}
	dirs := maps.Clone(g.inModule)
	for dir := range paths {
		dirs[dir] = true
	}
	for _, x := range slices.Sorted(maps.Keys(dirs)) {
		made := makers[x] && g.inModule[x]
		path := paths[x]
		if x == own {
			path = t.opts.sourcePkgPath
		}
		if !made && path == "" || !namesOneOf(x, puts) || !made && t.textPutInPath(path) == "" {
			continue
		}
		it, why := t, ""
		if g.inModule[x] && x != own {
			it, why = t.typesOfImporter(x)
		} else if x != own {
			it, why = t.typesOutside(g, x, path)
		}
		if why != "" {
			return why
		}
		if it != nil && it.putsInStd(puts) {
			return "the package in " + x + " writes " + key
		}
	}
	return ""
}

// typesOutside is typesOfImporter for a package of another module: one of the module that imports it
// knows its files.
func (t *translator) typesOutside(g *importerGraph, dir, path string) (*translator, string) {
	looks := t.opts.looks
	if r := looks.typed[dir]; r != nil {
		return r.t, r.why
	}
	r := &importerRead{why: "go2lean cannot read the package " + path}
	for _, x := range slices.Sorted(maps.Keys(reachNodes(map[string]bool{dir: true}, g.importers))) {
		if !g.inModule[x] {
			continue
		}
		it, _, _ := t.lookAtImporter(x)
		if it == nil {
			continue
		}
		srcs, err := it.opts.readPackage(path)
		if err != nil {
			continue
		}
		if p, err := typesOnly(srcs, it.depOptions(types.NewPackage(path, ""))); err == nil {
			r = &importerRead{t: p}
			break
		}
	}
	if looks.typed == nil {
		looks.typed = map[string]*importerRead{}
	}
	looks.typed[dir] = r
	return r.t, r.why
}

// putsInStd tells if the package can put a string in one of the objects of the standard library.
func (t *translator) putsInStd(puts []string) (found bool) {
	holds := func(ty types.Type) bool { return holdsText(ty) || hidesType(ty) }
	t.eachUse(func(stack []ast.Node, id *ast.Ident, x types.Object) {
		if found || x.Pkg() == nil || !isStdPath(x.Pkg().Path()) || !slices.Contains(puts, stdKey(x)) {
			return
		}
		switch x := x.(type) {
		case *types.Var:
			found = t.opensPlace(stack, id, false)
		case *types.Func:
			c := calledIn(stack, id)
			params := x.Signature().Params()
			// A call with constants only puts no such string.
			found = c == nil || slices.ContainsFunc(c.Args, func(a ast.Expr) bool {
				return t.info.Types[a].Value == nil && (holds(t.typeOf(a)) || holds(params.At(min(slices.Index(c.Args, a), params.Len()-1)).Type()))
			}) || holds(x.Signature().Results()) && t.opensPlace(stack[:len(stack)-callDepth(stack, c)], c, false)
		}
	})
	return found
}

// typesOfImporter is lookAtImporter with the files and the types only.
func (t *translator) typesOfImporter(dir string) (it *translator, why string) {
	looks := t.opts.looks
	r := looks.typed[dir]
	if r == nil {
		r = &importerRead{}
		if looks.session == nil {
			looks.session = NewSession()
		}
		srcs, opts, err := Load(dir, Options{Version: t.opts.Version, Session: looks.session, Imported: true, looks: &importerLooks{off: true}})
		if err == nil {
			r.t, err = typesOnly(srcs, opts)
		}
		if err != nil && !errors.Is(err, ErrNoGoFiles) {
			r.why, _, _ = strings.Cut(err.Error(), "\n")
			r.why = "go2lean cannot read the package in " + dir + " (" + r.why + ")"
		}
		if looks.typed == nil {
			looks.typed = map[string]*importerRead{}
		}
		looks.typed[dir] = r
	}
	return r.t, r.why
}

// typesOnly parses and type-checks a package, as check does, with no other look at it.
func typesOnly(srcs map[string][]byte, opts Options) (*translator, error) {
	fset := token.NewFileSet()
	if opts.shared != nil {
		fset = opts.shared.fset
	}
	t := &translator{fset: fset, opts: opts, info: &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{},
		Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}}}
	for _, name := range slices.Sorted(maps.Keys(srcs)) {
		f, err := parser.ParseFile(fset, name, srcs[name], parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		t.files = append(t.files, f)
	}
	conf := types.Config{Importer: newImporter(fset, &opts)}
	pkg, err := checkTypes(&conf, typesPath(opts.sourcePkgPath, t.files[0].Name.Name), fset, t.files, t.info, opts.Dir)
	if err != nil {
		return nil, err
	}
	t.pkg = pkg
	return t, nil
}

// namesOneOf tells if a Go file in dir, for any build, imports the package of one of the objects, such
// as os.Args, and has its name. It is also an answer for a package that go2lean cannot read.
func namesOneOf(dir string, objects []string) bool {
	files, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		return true
	}
	return slices.ContainsFunc(files, func(name string) bool {
		src, err := os.ReadFile(name)
		if err != nil {
			return true
		}
		f, err := parser.ParseFile(token.NewFileSet(), name, src, parser.ImportsOnly)
		if err != nil {
			return true
		}
		return slices.ContainsFunc(objects, func(o string) bool {
			dot := strings.LastIndex(o, ".")
			return hasWord(src, o[dot+1:]) && slices.ContainsFunc(f.Imports, func(im *ast.ImportSpec) bool {
				path, err := strconv.Unquote(im.Path.Value)
				return err != nil || path == o[:dot]
			})
		})
	})
}

// hasWord tells if src has the identifier word.
func hasWord(src []byte, word string) bool {
	part := func(r rune) bool { return r == '_' || unicode.IsLetter(r) || unicode.IsDigit(r) }
	for {
		i := bytes.Index(src, []byte(word))
		if i < 0 {
			return false
		}
		before, _ := utf8.DecodeLastRune(src[:i])
		after, _ := utf8.DecodeRune(src[i+len(word):])
		if !part(before) && !part(after) {
			return true
		}
		src = src[i+len(word):]
	}
}

// eachUse calls visit for each identifier of the code of the package, with the nodes around it, the
// outer one first.
func (t *translator) eachUse(visit func(stack []ast.Node, id *ast.Ident, o types.Object)) {
	for _, f := range t.files {
		var stack []ast.Node
		ast.Inspect(f, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if id, ok := n.(*ast.Ident); ok {
				if o := t.info.Uses[id]; o != nil {
					visit(stack, id, o)
				}
			}
			stack = append(stack, n)
			return true
		})
	}
}

// calledIn gives the call of the function that id names, with the nodes of stack around it, or nil
// if it is a function value there.
func calledIn(stack []ast.Node, id *ast.Ident) *ast.CallExpr {
	var cur ast.Node = id
	for i := len(stack) - 1; i >= 0; i-- {
		switch p := stack[i].(type) {
		case *ast.ParenExpr:
		case *ast.SelectorExpr:
			if p.Sel != cur {
				return nil
			}
		case *ast.IndexExpr:
			if p.X != cur {
				return nil
			}
		case *ast.IndexListExpr:
			if p.X != cur {
				return nil
			}
		case *ast.CallExpr:
			if p.Fun == cur {
				return p
			}
			return nil
		default:
			return nil
		}
		cur = stack[i]
	}
	return nil
}

// callDepth gives the number of nodes at the end of stack from the call c.
func callDepth(stack []ast.Node, c *ast.CallExpr) int {
	return len(stack) - slices.Index(stack, ast.Node(c))
}

// openPlace tells if code that has a value of type ty can write a string, or a value with one, in
// memory that other code has: in a slice, a map, a channel, behind a pointer, or through a function.
// Nobody can write a field of the library that is not exported, such as the name in an *os.File.
// If iface is true, an interface counts too, as its value can have such a place, but not an error.
func openPlace(ty types.Type, iface bool) bool {
	seen := map[types.Type]bool{}
	var open func(ty types.Type, mem bool) bool
	open = func(ty types.Type, mem bool) bool {
		if ty = types.Unalias(ty); ty == nil || seen[ty] {
			return false
		}
		seen[ty] = true
		defer delete(seen, ty)
		if isTypeParam(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			return mem && u.Info()&types.IsString != 0 || u.Kind() == types.UnsafePointer
		case *types.Pointer:
			return open(u.Elem(), true)
		case *types.Slice:
			return open(u.Elem(), true)
		case *types.Map:
			return open(u.Elem(), true) || open(u.Key(), true)
		case *types.Chan:
			return open(u.Elem(), true)
		case *types.Array:
			return open(u.Elem(), mem)
		case *types.Struct:
			n, _ := ty.(*types.Named)
			std := n != nil && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path())
			if std && mem && slices.ContainsFunc(slices.Collect(types.NewMethodSet(types.NewPointer(n)).Methods()), func(m *types.Selection) bool {
				return m.Obj().Exported() && stdPutsText(m.Obj().(*types.Func))
			}) {
				return true // l.SetPrefix(s), for a *log.Logger l
			}
			for f := range u.Fields() {
				if (f.Exported() || !std) && open(f.Type(), mem) {
					return true
				}
			}
		case *types.Signature:
			return holdsText(u.Params()) || open(u.Results(), mem)
		case *types.Interface:
			return mem || iface && !isError(ty) // mem: a place for a value with any method
		case *types.Tuple:
			return slices.ContainsFunc(slices.Collect(u.Variables()), func(v *types.Var) bool { return open(v.Type(), mem) })
		}
		return false
	}
	return open(ty, false)
}

// typesOf gives the types of a tuple, or ty.
func typesOf(ty types.Type) []types.Type {
	tup, ok := ty.(*types.Tuple)
	if !ok {
		return []types.Type{ty}
	}
	var out []types.Type
	for v := range tup.Variables() {
		out = append(out, v.Type())
	}
	return out
}

// assertsError tells if the package gets the value in an error, with a type assertion, a switch on
// the type or a function of package errors: it can then write a field of it.
func (t *translator) assertsError() bool {
	return slices.ContainsFunc(t.files, func(f *ast.File) (found bool) {
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeAssertExpr:
				found = found || types.IsInterface(t.typeOf(n.X))
			case *ast.Ident:
				fn, ok := t.info.Uses[n].(*types.Func)
				found = found || ok && fn.Pkg() != nil && fn.Pkg().Path() == "errors" && strings.HasPrefix(fn.Name(), "As")
			}
			return !found
		})
		return found
	})
}

// stdPutsText tells if the method fn of the standard library can put a string, or a value with one,
// in its receiver. Those that write it to a file or a log do not, and ReadFrom reads only bytes.
func stdPutsText(fn *types.Func) bool {
	if fn.Pkg() == nil || !isStdPath(fn.Pkg().Path()) || fn.Pkg().Path() == "regexp" {
		return false
	}
	for _, name := range []string{"Write", "Read", "Print", "Fatal", "Panic", "Output", "Log", "Debug", "Info", "Warn", "Error"} {
		if strings.HasPrefix(fn.Name(), name) {
			return false
		}
	}
	return takesText(fn)
}

// takesText tells if a parameter of fn can have a string.
func takesText(fn *types.Func) bool {
	return fn != nil && slices.ContainsFunc(slices.Collect(fn.Signature().Params().Variables()), func(v *types.Var) bool {
		n := namedOf(v.Type())
		if n != nil && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "time" && n.Obj().Name() == "Time" {
			return false // SetDeadline
		}
		return holdsText(v.Type()) || hidesType(v.Type())
	})
}

// opensPlace tells if the code around e, an expression with the nodes of stack around it, can write
// a place in the value of e: it writes one, or gives the value or its address to other code or to a
// variable, and openPlace tells that a value of its type has such a place.
func (t *translator) opensPlace(stack []ast.Node, e ast.Expr, iface bool) bool {
	open := func(ty types.Type) bool {
		return openPlace(ty, iface) || iface && ty != nil && slices.ContainsFunc(typesOf(ty), isError) && t.assertsError()
	}
	cur := e
	for i := len(stack) - 1; i >= 0; i-- {
		switch p := stack[i].(type) {
		case *ast.ParenExpr:
			cur = p
		case *ast.StarExpr:
			cur = p
		case *ast.SelectorExpr:
			if p.Sel != cur {
				if s := t.info.Selections[p]; s == nil || s.Kind() != types.FieldVal {
					// A method of this module is a use of its own.
					fn, _ := t.info.Uses[p.Sel].(*types.Func)
					hidden := iface && types.IsInterface(t.typeOf(cur)) && takesText(fn) // a method of any type
					if fn == nil || !hidden && !stdPutsText(fn) {
						return false
					}
					c := calledIn(stack[:i+1], p.Sel)
					return c == nil || slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return t.info.Types[a].Value == nil })
				}
			}
			cur = p
		case *ast.IndexExpr:
			if p.X != cur {
				return false
			}
			cur = p
		case *ast.SliceExpr:
			if p.X != cur {
				return false
			}
			cur = p
		case *ast.TypeAssertExpr:
			if p.Type == nil {
				return true // a switch on the type
			}
			cur = p
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, cur) {
				return holdsText(t.typeOf(cur))
			}
			return open(t.typeOf(cur))
		case *ast.SendStmt:
			return open(t.typeOf(cur))
		case *ast.UnaryExpr:
			return p.Op == token.AND || open(t.typeOf(p))
		case *ast.RangeStmt:
			if _, ok := t.typeOf(cur).Underlying().(*types.Signature); ok {
				return true
			}
			return p.X != cur || open(elemOf(t.typeOf(cur)))
		case *ast.CallExpr:
			if p.Fun == cur {
				return true // a function value, which can put its argument there
			}
			if b, ok := t.info.Uses[identOf(ast.Unparen(p.Fun))].(*types.Builtin); ok {
				if slices.Contains([]string{"len", "cap", "print", "println"}, b.Name()) {
					return false
				}
			}
			return open(t.typeOf(cur))
		case *ast.BinaryExpr, *ast.ExprStmt, *ast.IfStmt, *ast.ForStmt, *ast.SwitchStmt, *ast.CaseClause, *ast.IncDecStmt, *ast.GoStmt, *ast.DeferStmt:
			return false
		default:
			return open(t.typeOf(cur))
		}
	}
	return false
}

// textPutBy looks at each package of from in the module, but this one, that can
// make a string that shares memory. gives tells if it gives something with a type that holds it on.
func (t *translator) textPutBy(from func(*importerGraph) map[string]bool, gives func(it *translator, holds func(types.Type) bool) bool) string {
	if t.opts.Dir == "" || t.opts.source || t.opts.looks.off {
		return ""
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return ""
	}
	g, own := t.importerGraphOf(root), realPath(t.opts.Dir)
	makers := t.textMakersOf(g)
	for _, x := range slices.Sorted(maps.Keys(from(g))) {
		if x == own || !g.inModule[x] || !makers[x] {
			continue
		}
		// The whole look at a package takes long, and its types are enough to see that it gives nothing.
		if it, why := t.typesOfImporter(x); why == "" && (it == nil || !gives(it, holdsText) && !gives(it, hidesType)) {
			continue
		}
		it, name, why := t.lookAtImporter(x)
		if it == nil {
			if why != "" {
				return why
			}
			continue
		}
		if it.sharedTexts().lost != nil && gives(it, holdsText) || it.textMethod(t.opts.sourcePkgPath) != "" && gives(it, hidesType) {
			return "the package in " + name + " gives it such a string"
		}
	}
	return ""
}

// copiesElsewhere tells if a package that has no check for the nodes of this one can copy a value
// with no name of its type: it uses reflect or unsafe, and does not import this one.
func (t *translator) copiesElsewhere() bool {
	if t.opts.Dir == "" || t.opts.source || t.opts.looks.off {
		return false
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return false
	}
	g := t.importerGraphOf(root)
	checked := reachNodes(map[string]bool{realPath(t.opts.Dir): true}, g.importers)
	for dir := range g.unsafe {
		if !checked[dir] {
			return true
		}
	}
	return g.unsafe == nil
}

// hidesNode gives a place in the function fd, or in initCode, that gives a node to memory or to code
// whose type does not name it, or nil. result tells if the code returns one in a result with such
// a type: then each other function can get the node with no name of it.
func (t *translator) hidesNode(fd *ast.FuncDecl) (at ast.Node, result bool) {
	if fd == nil || fd.Body == nil {
		return nil, false
	}
	if t.paramUses == nil {
		t.findParamUses()
	}
	b := t.newBodyFlow(fd)
	// into records the store of the value e, or of the value i of a call, in a place of type ty.
	into := func(ty types.Type, e ast.Expr, i int) {
		if at == nil && t.hidesNodeIn(ty) && t.givesNode(e, i) {
			at = e
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				if b.ownPlace(l) {
					continue
				}
				if len(n.Lhs) == len(n.Rhs) {
					into(t.placeType(l), n.Rhs[i], 0)
				} else {
					into(t.placeType(l), n.Rhs[0], i)
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{n.Key, n.Value} {
				if l != nil && n.Tok == token.ASSIGN && !b.ownPlace(l) && t.hidesNodeIn(t.placeType(l)) && at == nil {
					at = n
				}
			}
		case *ast.SendStmt:
			if c, ok := t.typeOf(n.Chan).Underlying().(*types.Chan); ok && !b.ownMemory(n.Chan) {
				into(c.Elem(), n.Value, 0)
			}
		case *ast.ReturnStmt:
			var sig *types.Signature
			for p := b.parent[n]; p != nil && sig == nil; p = b.parent[p] {
				if lit, ok := p.(*ast.FuncLit); ok {
					sig, _ = t.typeOf(lit).Underlying().(*types.Signature)
				}
			}
			if sig == nil {
				sig = t.funcObj(fd).Signature()
			}
			for i := range sig.Results().Len() {
				if len(n.Results) == sig.Results().Len() {
					result = result || t.hidesNodeIn(sig.Results().At(i).Type()) && t.givesNode(n.Results[i], 0)
				} else {
					result = result || t.hidesNodeIn(sig.Results().At(i).Type())
				}
			}
		case *ast.CallExpr:
			t.hidesInCall(b, n, into)
		}
		return at == nil
	})
	return at, result
}

// hidesInCall calls into for each argument of the call c that other code can keep.
func (t *translator) hidesInCall(b *bodyFlow, c *ast.CallExpr, into func(ty types.Type, e ast.Expr, i int)) {
	fun := ast.Unparen(c.Fun)
	if _, isLit := fun.(*ast.FuncLit); isLit || t.info.Types[fun].IsType() {
		return
	}
	fn, _ := t.info.Uses[identOf(fun)].(*types.Func)
	if bi, ok := t.info.Uses[identOf(fun)].(*types.Builtin); ok {
		switch bi.Name() {
		case "panic":
			if !b.fromRecover(c.Args[0]) {
				into(types.Universe.Lookup("any").Type(), c.Args[0], 0)
			}
		case "append", "copy":
			if !b.ownMemory(c.Args[0]) {
				for _, a := range c.Args[1:] {
					into(elemOf(t.typeOf(c.Args[0])), a, 0)
				}
			}
		}
		return
	}
	var recv ast.Expr
	if sel, ok := fun.(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil && t.info.Selections[sel].Kind() == types.MethodVal {
		recv = sel.X
	}
	switch {
	case fn == nil: // a function value
	case fn.Pkg() == nil, fn.Pkg() == t.pkg && !types.IsInterface(recvTypeOf(fn)):
		return // see sharedNode for the functions of the package
	case t.isStd(fn) && !stdKeepsValue[fn.FullName()] && fn.Pkg().Path() != "log/slog": // its Handler can be any
		if !t.stdOpens(b, c, fn, recv) {
			return
		}
		for _, a := range c.Args {
			into(types.Universe.Lookup("any").Type(), a, 0)
		}
		return
	}
	sig, ok := t.typeOf(fun).Underlying().(*types.Signature)
	if !ok {
		return
	}
	for i, a := range c.Args {
		into(sig.Params().At(min(i, sig.Params().Len()-1)).Type(), a, 0)
	}
}

// stdOpens tells if the call c of the function fn of the standard library gets something that other
// code has and that can keep another argument. The library keeps a node only there: maps.Copy(m, x),
// l.PushBack(x), errors.As(x, &v), slices.IndexFunc(s, h.Keep), heap.Push(h.Queue, x).
func (t *translator) stdOpens(b *bodyFlow, c *ast.CallExpr, fn *types.Func, recv ast.Expr) bool {
	// ownMemory does not know what a *log.Logger has.
	if recv != nil && (!holdsVisible(t.typeOf(recv)) && !b.ownPlace(recv) || !b.ownMemory(recv)) && !b.ownLibValue(recv) && !stdOnlyReads(fn) {
		ty := t.typeOf(recv)
		if n := namedOf(ty); n != nil && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path()) && !types.IsInterface(n) && stdTakesAny(n) || t.hidesNodeIn(ty) {
			return true
		}
	}
	params := fn.Signature().Params()
	return slices.ContainsFunc(c.Args, func(a ast.Expr) bool {
		ty := t.typeOf(a)
		switch u := ty.Underlying().(type) {
		case *types.Pointer, *types.Slice, *types.Map, *types.Chan:
			if t.hidesNodeIn(ty) && !b.ownMemory(a) && !b.ownLibValue(a) {
				return true
			}
		case *types.Signature:
			if t.hidesNodeIn(u.Params()) {
				if _, ok := ast.Unparen(a).(*ast.FuncLit); ok {
					return false
				}
				f, ok := t.info.Uses[identOf(ast.Unparen(a))].(*types.Func)
				return !ok || f.Pkg() != t.pkg || types.IsInterface(recvTypeOf(f))
			}
		}
		// The library can call a method of a, as heap.Push does.
		at, ok := t.info.Types[c.Fun].Type.(*types.Signature)
		if !ok || params.Len() == 0 {
			return false
		}
		in, ok := at.Params().At(min(slices.Index(c.Args, a), params.Len()-1)).Type().Underlying().(*types.Interface)
		if n := namedOf(ty); !ok || n != nil && n.Obj().Pkg() == t.pkg && !types.IsInterface(n) {
			return false
		}
		for m := range in.Methods() {
			if t.hidesNodeIn(m.Signature().Params()) && !isContext(ty) {
				return true
			}
		}
		return false
	})
}

// stdOnlyReads tells if the method fn of the standard library keeps none of its arguments.
func stdOnlyReads(fn *types.Func) bool {
	switch path := fn.Pkg().Path(); {
	case path == "log":
		return fn.Name() != "SetOutput"
	case path == "testing":
		return true
	case strings.HasPrefix(path, "encoding/"):
		return true
	}
	return false
}

// stdTakesAny tells if code can put a value of any type in a value of the type n of the standard library.
func stdTakesAny(n *types.Named) bool {
	seen := map[types.Type]bool{}
	var look func(ty types.Type) bool
	look = func(ty types.Type) bool {
		if seen[ty] {
			return false
		}
		seen[ty] = true
		switch u := ty.Underlying().(type) {
		case *types.Interface, *types.Signature:
			return true
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		case *types.Pointer:
			return look(u.Elem())
		case *types.Slice:
			return look(u.Elem())
		case *types.Array:
			return look(u.Elem())
		case *types.Map:
			return look(u.Key()) || look(u.Elem())
		case *types.Chan:
			return look(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if look(f.Type()) {
					return true
				}
			}
		}
		return false
	}
	return look(n)
}

// ownLibValue tells if e is a local variable with a new value of the library, such as list.New(), and
// the code only calls its methods: nothing else has its memory.
func (b *bodyFlow) ownLibValue(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	v, ok := b.t.info.Uses[id].(*types.Var)
	if !ok || isGlobalVar(v) || v.Pos() < b.fd.Body.Pos() || v.Pos() >= b.fd.Body.End() {
		return false
	}
	fresh := false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok && as.Tok == token.DEFINE && len(as.Lhs) == len(as.Rhs) {
			for i, l := range as.Lhs {
				fresh = fresh || b.t.info.Defs[l.(*ast.Ident)] == v && b.newList(as.Rhs[i])
			}
		}
		return true
	})
	return fresh && !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool {
		sel, ok := b.outer(id).(*ast.SelectorExpr)
		if !ok || b.t.info.Selections[sel] == nil || b.t.info.Selections[sel].Kind() != types.MethodVal {
			return true
		}
		c, ok := b.outer(sel).(*ast.CallExpr)
		return !ok || ast.Unparen(c.Fun) != ast.Expr(sel)
	})
}

// newList tells if e is a call of a function of the library that makes a new value.
func (b *bodyFlow) newList(e ast.Expr) bool {
	if b.fromLibrary(e) {
		return true
	}
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := b.t.callee(c)
	return fn != nil && (fn.FullName() == "container/list.New" || fn.FullName() == "container/ring.New")
}

// recvTypeOf gives the type of the receiver of fn, or an empty struct if it has none.
func recvTypeOf(fn *types.Func) types.Type {
	if r := fn.Signature().Recv(); r != nil {
		return r.Type()
	}
	return types.NewStruct(nil, nil)
}

// fromRecover tells if e is a variable that only recover() gives its value: a panic with it goes on.
func (b *bodyFlow) fromRecover(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	v, found, other := b.t.info.Uses[id], false, false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		as, ok := n.(*ast.AssignStmt)
		if !ok {
			return true
		}
		for i, l := range as.Lhs {
			if x, ok := l.(*ast.Ident); ok && b.t.info.ObjectOf(x) == v {
				var c *ast.CallExpr
				if len(as.Lhs) == len(as.Rhs) {
					c, _ = ast.Unparen(as.Rhs[i]).(*ast.CallExpr)
				}
				if c != nil && isBuiltinCall(b.t.info, c, "recover") {
					found = true
				} else {
					other = true
				}
			}
		}
		return true
	})
	return found && !other
}

// ownPlace tells if the place e is the blank identifier, or is in a local variable, in itself or in
// memory that only the body has.
func (b *bodyFlow) ownPlace(e ast.Expr) bool {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok && id.Name == "_" {
		return true
	}
	return b.rootVar(e) != nil || b.ownBase(e)
}

// ownMemory is ownPlace for the memory of a slice, a map, a channel or a pointer.
func (b *bodyFlow) ownMemory(e ast.Expr) bool {
	switch b.t.typeOf(e).Underlying().(type) {
	case *types.Struct, *types.Array: // m.Store(x), for a sync.Map m
		return b.ownPlace(e)
	}
	return b.newValue(e, nil) || b.ownBase(e)
}

// ownBase tells if the place e is in the memory of a local variable that no other code has.
func (b *bodyFlow) ownBase(e ast.Expr) bool {
	id := baseIdent(e)
	if id == nil {
		return false
	}
	v, ok := b.t.info.ObjectOf(id).(*types.Var)
	return ok && !isGlobalVar(v) && b.isFresh(v)
}

// placeType gives the type of the place e, also of one that an assignment declares.
func (t *translator) placeType(e ast.Expr) types.Type {
	if ty := t.typeOf(e); ty != nil {
		return ty
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if o := t.info.ObjectOf(id); o != nil {
			return o.Type()
		}
	}
	return nil
}

// stdHolds tells if a value of the named type of the standard library can have a value of any type,
// which other code put in it.
func stdHolds(n *types.Named) bool {
	switch n.Obj().Pkg().Path() {
	case "sync":
		return n.Obj().Name() == "Map" || n.Obj().Name() == "Pool"
	case "sync/atomic":
		return n.Obj().Name() == "Value"
	case "container/list", "container/ring", "reflect", "iter":
		return true
	}
	return false
}

// nodeBoxes has the types with no name of a node in which the code of a package puts one. Most errors,
// contexts and values of the standard library have none, so each such type counts only if the code can
// make one that does: struct{ error; N any }{nil, n}, &http.Server{Handler: h{n}}.
type nodeBoxes struct {
	errors, contexts bool
	std              map[*types.TypeName]bool
	allStd           bool         // each struct of the library
	unnamed          []types.Type // struct types with no name, which a struct of the library can have too
}

// nodeBoxes finds them. It looks at each type that the code uses, also one with no name, and for the
// errors at the types that its imports declare. What the code of an import does is not here: if it
// knows the node, it gives a hidden result (hidesNode), and else it got the node in an any.
func (t *translator) nodeBoxes() *nodeBoxes {
	if t.boxes != nil {
		return t.boxes
	}
	x := &nodeBoxes{std: map[*types.TypeName]bool{}}
	t.boxes = x
	var errs, ctxs, structs []types.Type
	seen := map[types.Type]bool{}
	look := func(ty types.Type, ctx bool) {
		if p, ok := types.Unalias(ty).(*types.Pointer); ok {
			ty = p.Elem()
		}
		if ty == nil || seen[ty] || types.IsInterface(ty) {
			return
		}
		seen[ty] = true
		if _, ok := types.Unalias(ty).(*types.Struct); ok {
			structs = append(structs, ty)
		}
		if t.isErrorType(ty) {
			errs = append(errs, ty)
		}
		if ctx && hasEach(ty, t.pkg, "Deadline", "Value") {
			ctxs = append(ctxs, ty)
		}
	}
	for _, o := range t.info.Defs {
		if tn, ok := o.(*types.TypeName); ok {
			look(tn.Type(), true)
		}
	}
	for _, tv := range t.info.Types {
		look(tv.Type, true)
	}
	for _, p := range t.importsOf(t.pkg) {
		for _, n := range p.Scope().Names() {
			if tn, ok := p.Scope().Lookup(n).(*types.TypeName); ok {
				look(tn.Type(), false)
			}
		}
	}
	has := func(ty types.Type) bool {
		ptr := types.NewPointer(ty)
		return t.nodePtr(ptr) || t.nodeTypes(ty, true) || t.methodGivesNode(ptr)
	}
	// One can have another.
	for n := -1; n != x.size(); {
		n = x.size()
		x.errors = x.errors || slices.ContainsFunc(errs, has)
		x.contexts = x.contexts || slices.ContainsFunc(ctxs, has)
		structs = slices.DeleteFunc(structs, func(ty types.Type) bool {
			if has(ty) {
				x.unnamed = append(x.unnamed, ty)
				return true
			}
			return false
		})
		for _, f := range t.files {
			ast.Inspect(f, func(n ast.Node) bool {
				t.boxedAt(n, x)
				return true
			})
		}
	}
	return x
}

// addStd adds the struct type n of the library, and each one in which code can get what is in n: the
// flag.Flag of a flag.FlagSet, or the io.PipeReader of an io.PipeWriter. These are the types of its
// package, those of its fields, and those that its methods give or hand to a function.
func (x *nodeBoxes) addStd(n *types.Named) {
	if x.std[n.Obj()] || !stdTakesAny(n) {
		return
	}
	x.std[n.Obj()] = true
	add := func(ty types.Type) {
		typesIn(ty, func(ty types.Type) {
			if m := stdStruct(ty); m != nil {
				x.addStd(m)
			}
		})
	}
	add(n.Underlying())
	scope := n.Obj().Pkg().Scope()
	for _, name := range scope.Names() {
		if tn, ok := scope.Lookup(name).(*types.TypeName); ok && !tn.IsAlias() {
			add(tn.Type())
		}
	}
	ms := types.NewMethodSet(types.NewPointer(n))
	for i := range ms.Len() {
		m, ok := ms.At(i).Obj().(*types.Func)
		if !ok || !m.Exported() {
			continue
		}
		add(m.Signature().Results())
		for v := range m.Signature().Params().Variables() {
			if f, ok := v.Type().Underlying().(*types.Signature); ok {
				add(f.Params())
			}
		}
	}
}

func (x *nodeBoxes) size() int {
	n := len(x.std) + len(x.unnamed)
	for _, b := range []bool{x.errors, x.contexts} {
		if b {
			n++
		}
	}
	return n
}

// boxedAt adds to x the types of the standard library that get a node at n: in a literal, a field or
// a call.
func (t *translator) boxedAt(n ast.Node, x *nodeBoxes) {
	box := func(ty types.Type) {
		if n := stdStruct(ty); n != nil {
			x.addStd(n)
		}
	}
	// into is for the store of the value e, or of the value i of a call, in the place l. With no value it
	// is for an address of l, or for a range.
	into := func(l, e ast.Expr, i int) {
		store := func(ty types.Type) {
			if n := stdStruct(ty); n != nil && !x.std[n.Obj()] && t.hidesNodeIn(t.typeOf(l)) && (e == nil || t.givesNode(e, i)) {
				box(n)
			}
		}
		for p := l; p != nil; {
			switch q := ast.Unparen(p).(type) {
			case *ast.SelectorExpr:
				p = q.X
				// The field can be one of an embedded struct of the library.
				if sel := t.info.Selections[q]; sel != nil && sel.Kind() == types.FieldVal {
					ty := sel.Recv()
					for _, j := range sel.Index()[:len(sel.Index())-1] {
						if p, ok := ty.Underlying().(*types.Pointer); ok {
							ty = p.Elem()
						}
						if u, ok := ty.Underlying().(*types.Struct); ok {
							ty = u.Field(j).Type()
							store(ty)
						}
					}
				}
			case *ast.IndexExpr:
				p = q.X
			case *ast.StarExpr:
				p = q.X
			default:
				return
			}
			store(t.typeOf(p))
		}
	}
	switch n := n.(type) {
	case *ast.CompositeLit:
		if s := stdStruct(t.typeOf(n)); s != nil && !x.std[s.Obj()] && slices.ContainsFunc(n.Elts, func(e ast.Expr) bool {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				e = kv.Value
			}
			return t.givesNode(e, 0)
		}) {
			box(s)
		}
	case *ast.AssignStmt:
		for i, l := range n.Lhs {
			if len(n.Lhs) == len(n.Rhs) {
				into(l, n.Rhs[i], 0)
			} else {
				into(l, n.Rhs[0], i)
			}
		}
	case *ast.RangeStmt:
		for _, l := range []ast.Expr{n.Key, n.Value} {
			if l != nil {
				into(l, nil, 0)
			}
		}
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			into(n.X, nil, 0)
		}
	case *ast.CallExpr:
		if t.info.Types[n.Fun].IsType() {
			if t.givesNode(n.Args[0], 0) {
				box(t.typeOf(n))
			}
			return
		}
		fn := t.callee(n)
		if fn == nil || fn.Pkg() == nil || !t.isStd(fn) || fn.Signature().Recv() != nil && stdOnlyReads(fn) || !slices.ContainsFunc(n.Args, func(a ast.Expr) bool { return t.givesNode(a, 0) }) {
			return
		}
		box(recvTypeOf(fn))
		for v := range fn.Signature().Results().Variables() {
			box(v.Type())
			x.contexts = x.contexts || isContext(v.Type())
		}
	}
}

// stdStruct gives the struct type of the standard library that ty is or points to, or nil.
func stdStruct(ty types.Type) *types.Named {
	if ty == nil {
		return nil
	}
	n := namedOf(ty)
	if n == nil || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path()) {
		return nil
	}
	if _, ok := n.Underlying().(*types.Struct); !ok {
		return nil
	}
	return n
}

// stdHasNode tells if the code can put a node in a value of the struct type n of the library, or in one
// that it has.
func (t *translator) stdHasNode(n *types.Named) (found bool) {
	x := t.nodeBoxes()
	if x.allStd {
		return stdTakesAny(n)
	}
	if len(x.std)+len(x.unnamed) > 0 {
		typesIn(n, func(ty types.Type) {
			m, ok := ty.(*types.Named)
			found = found || ok && (x.std[m.Obj()] || slices.ContainsFunc(x.unnamed, func(u types.Type) bool { return types.Identical(u, m.Underlying()) }))
		})
	}
	return found
}

// hasEach tells if ty or a pointer to it has the methods.
func hasEach(ty types.Type, pkg *types.Package, names ...string) bool {
	return !slices.ContainsFunc(names, func(name string) bool {
		o, _, _ := types.LookupFieldOrMethod(types.NewPointer(ty), true, pkg, name)
		_, ok := o.(*types.Func)
		return !ok
	})
}

// hidesNodeIn tells if a place of type ty can have a node that the type does not name.
func (t *translator) hidesNodeIn(ty types.Type) bool {
	return t.nodeTypes(ty, false)
}

// nodeTypes tells if a value of type ty can have a node in an interface, a function or an
// unsafe.Pointer, or, if named is true, in a pointer to a node too. An error, a context and a struct of
// the standard library can only if the code puts one there (nodeBoxes), but for the types of stdHolds.
func (t *translator) nodeTypes(ty types.Type, named bool) bool {
	seen := map[types.Type]bool{}
	var look func(ty types.Type) bool
	look = func(ty types.Type) bool {
		if ty = types.Unalias(ty); ty == nil || seen[ty] {
			return false
		}
		seen[ty] = true
		if isContext(ty) {
			return t.nodeBoxes().contexts
		}
		if t.nodePtr(ty) && !isTypeParam(ty) {
			return named
		}
		if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path()) && !types.IsInterface(ty) {
			if stdHolds(n) {
				return true
			}
			if args := n.TypeArgs(); args != nil {
				return slices.ContainsFunc(slices.Collect(args.Types()), look)
			}
			if _, ok := ty.Underlying().(*types.Struct); ok {
				return t.stdHasNode(n)
			}
		}
		if isTypeParam(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		case *types.Interface:
			return !isError(ty) || t.errorHasNode()
		case *types.Signature:
			// It gives a result, hands a value to a function that it gets, as an iterator does, or
			// fills a slice.
			if look(u.Results()) {
				return true
			}
			for v := range u.Params().Variables() {
				if f, ok := v.Type().Underlying().(*types.Signature); ok {
					if look(f.Params()) {
						return true
					}
				} else if named && !t.nodePtr(v.Type()) && t.reachesNode(v.Type()) {
					return true
				}
			}
		case *types.Pointer:
			return look(u.Elem())
		case *types.Slice:
			return look(u.Elem())
		case *types.Array:
			return look(u.Elem())
		case *types.Chan:
			return look(u.Elem())
		case *types.Map:
			return look(u.Key()) || look(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if look(f.Type()) {
					return true
				}
			}
		case *types.Tuple:
			return slices.ContainsFunc(slices.Collect(u.Variables()), func(v *types.Var) bool { return look(v.Type()) })
		}
		return false
	}
	return look(ty)
}

// givesNode tells if the value of e, or the value i if e is a call with more than one, can have a node
// in it, or a method or a function that gives one.
func (t *translator) givesNode(e ast.Expr, i int) bool {
	e = ast.Unparen(e)
	if tv := t.info.Types[e]; isNil(t.info, e) || tv.Value != nil {
		return false
	}
	ty := t.typeOf(e)
	if tup, ok := ty.(*types.Tuple); ok {
		if i >= tup.Len() {
			return false
		}
		ty = tup.At(i).Type()
	}
	if ty == nil {
		ty = t.placeType(e)
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND && !t.nodePtr(ty) {
			return t.givesNode(lit, 0) || t.methodGivesNode(ty)
		}
	case *ast.CompositeLit:
		return t.methodGivesNode(ty) || slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return t.givesNode(el, 0)
		})
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() {
			return t.givesNode(x.Args[0], 0) || t.methodGivesNode(ty)
		}
		if isBuiltinCall(t.info, x, "make") || isBuiltinCall(t.info, x, "new") || isBuiltinCall(t.info, x, "recover") {
			return false
		}
		// Code that does not import the package of the node has one only if it got it.
		if fn := t.callee(x); fn != nil && fn.Pkg() != nil && fn.Pkg() != t.pkg && !t.seesNodes(fn.Pkg()) && !types.IsInterface(recvTypeOf(fn)) {
			return slices.ContainsFunc(recvArgs(t, x), func(a ast.Expr) bool { return t.givesNode(a, 0) })
		}
	}
	return t.nodeTypes(ty, true) || t.methodGivesNode(ty)
}

// seesNodes tells if the package p declares a marked type, or imports one that does.
func (t *translator) seesNodes(p *types.Package) bool {
	return slices.ContainsFunc(t.markedTypes(), func(tn *types.TypeName) bool {
		return tn.Pkg() != nil && (tn.Pkg().Path() == p.Path() || slices.ContainsFunc(t.importsOf(p), func(q *types.Package) bool { return q.Path() == tn.Pkg().Path() }))
	})
}

// methodGivesNode tells if a method of a value of type ty, of a package that can have a node, gives
// something that can have one, in a result or to a function or a slice that it gets.
func (t *translator) methodGivesNode(ty types.Type) bool {
	if ty == nil || types.IsInterface(ty) {
		return false
	}
	ms := types.NewMethodSet(ty)
	for i := range ms.Len() {
		m, ok := ms.At(i).Obj().(*types.Func)
		if !ok || m.Pkg() == nil || m.Pkg() != t.pkg && !t.seesNodes(m.Pkg()) {
			continue
		}
		if t.nodeTypes(m.Signature(), true) {
			return true
		}
	}
	return false
}

// namedOf gives the named type of ty, or the one that it points to, or nil.
func namedOf(ty types.Type) *types.Named {
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	n, _ := types.Unalias(ty).(*types.Named)
	return n
}
