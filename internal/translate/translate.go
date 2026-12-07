// Package translate translates a Go package into a Lean 4 model.
//
// Each Go function becomes a Lean function in the GoM monad, and each
// function's contract (its //lean:requires and //lean:ensures comments)
// becomes a Lean definition F.spec. The proofs are in a separate file that
// the translator makes one time; see ProofStub.
//
// The translator never drops Go code. If it cannot translate a construct, it
// gives an error with the source position.
package translate

import (
	"errors"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

// Options control the translation.
type Options struct {
	// Root is the first part of the Lean module and namespace names,
	// for example "Examples" gives Examples.Gen.Abs and Examples.Abs.
	Root string
}

// Func is a translated function, for the proof stubs.
type Func struct {
	Name   string   // Lean name
	Params []string // Lean parameter names
}

// Result is the translation of one Go package.
type Result struct {
	Module    string // Lean module name, from the package name: abs → Abs
	Namespace string // Root.Module
	Gen       string // the content of Gen/<Module>.lean
	Funcs     []Func // the functions, in dependency order
}

// Error is a translation error at a source position.
type Error struct {
	Pos token.Position
	Msg string
}

func (e *Error) Error() string {
	return fmt.Sprintf("%s:%d:%d: %s", filepath.Base(e.Pos.Filename), e.Pos.Line, e.Pos.Column, e.Msg)
}

// Dir translates the Go package in dir. Test files are not read.
func Dir(dir string, opts Options) (*Result, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	srcs := map[string][]byte{}
	for _, e := range entries {
		n := e.Name()
		if e.IsDir() || !strings.HasSuffix(n, ".go") || strings.HasSuffix(n, "_test.go") {
			continue
		}
		b, err := os.ReadFile(filepath.Join(dir, n))
		if err != nil {
			return nil, err
		}
		srcs[filepath.Join(dir, n)] = b
	}
	if len(srcs) == 0 {
		return nil, fmt.Errorf("%s: no Go files", dir)
	}
	return Sources(srcs, opts)
}

// Sources translates one package, given as a map from file name to source.
func Sources(srcs map[string][]byte, opts Options) (*Result, error) {
	if opts.Root == "" {
		opts.Root = "Gen"
	}
	fset := token.NewFileSet()
	names := make([]string, 0, len(srcs))
	for n := range srcs {
		names = append(names, n)
	}
	sort.Strings(names)
	var files []*ast.File
	for _, n := range names {
		f, err := parser.ParseFile(fset, n, srcs[n], parser.ParseComments)
		if err != nil {
			return nil, err
		}
		files = append(files, f)
	}
	info := &types.Info{
		Types:  map[ast.Expr]types.TypeAndValue{},
		Defs:   map[*ast.Ident]types.Object{},
		Uses:   map[*ast.Ident]types.Object{},
		Scopes: map[ast.Node]*types.Scope{},

		Selections: map[*ast.SelectorExpr]*types.Selection{},
	}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil)}
	pkg, err := conf.Check(files[0].Name.Name, fset, files, info)
	if err != nil {
		return nil, err
	}
	t := &translator{
		fset:  fset,
		files: files,
		pkg:   pkg,
		info:  info,
		opts:  opts,
		used:  map[*ast.CommentGroup]bool{},
	}
	return t.run()
}

type translator struct {
	fset  *token.FileSet
	files []*ast.File
	pkg   *types.Package
	info  *types.Info
	opts  Options
	errs  []*Error
	used  map[*ast.CommentGroup]bool // //lean: comment groups that were read

	funcNames map[string]bool // package-level function names
}

// errorf records an error at the position of n and returns a placeholder,
// so that the translation can continue and find more errors.
func (t *translator) errorf(pos token.Pos, format string, args ...any) string {
	t.errs = append(t.errs, &Error{Pos: t.fset.Position(pos), Msg: fmt.Sprintf(format, args...)})
	return "sorry"
}

// unsupported records an error for a Go construct that the translator does
// not support yet. issue is the GitHub issue that adds it.
func (t *translator) unsupported(n ast.Node, what string, issue int) string {
	return t.errorf(n.Pos(), "unsupported: %s (issue #%d)", what, issue)
}

func (t *translator) run() (*Result, error) {
	mod := pascal(t.pkg.Name())
	ns := t.opts.Root + "." + mod

	var structs []*ast.TypeSpec
	var funcs []*ast.FuncDecl
	t.funcNames = map[string]bool{}
	for _, f := range t.files {
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Recv != nil {
					t.unsupported(d, "methods", 3)
					continue
				}
				if d.Body == nil {
					t.unsupported(d, "functions without a body", 6)
					continue
				}
				if d.Type.TypeParams != nil {
					t.unsupported(d, "generic functions", 6)
					continue
				}
				if d.Name.Name == "init" || d.Name.Name == "_" {
					t.unsupported(d, "init functions", 6)
					continue
				}
				funcs = append(funcs, d)
				t.funcNames[d.Name.Name] = true
			case *ast.GenDecl:
				switch d.Tok {
				case token.IMPORT, token.CONST:
					// Constants are folded where they are used.
				case token.VAR:
					t.unsupported(d, "package-level variables", 5)
				case token.TYPE:
					for _, s := range d.Specs {
						ts := s.(*ast.TypeSpec)
						if _, ok := ts.Type.(*ast.StructType); !ok || ts.TypeParams != nil || ts.Assign.IsValid() {
							t.unsupported(ts, "type declarations other than structs", 3)
							continue
						}
						structs = append(structs, ts)
					}
				}
			}
		}
	}

	funcs = t.order(funcs)

	var b strings.Builder
	fmt.Fprintf(&b, "/-\nGenerated by go2lean from package %s. Do not edit:\n`go2lean gen` overwrites this file.\n-/\n", t.pkg.Name())
	b.WriteString("import Go2Lean\n\nopen Go2Lean Std.WP\n\n")
	b.WriteString("set_option linter.unusedVariables false\n\n")
	fmt.Fprintf(&b, "namespace %s\n", ns)

	for _, s := range t.orderStructs(structs) {
		b.WriteString("\n")
		b.WriteString(t.structDecl(s))
	}

	res := &Result{Module: mod, Namespace: ns}
	for _, fd := range funcs {
		fn := t.funcDecl(fd)
		b.WriteString("\n")
		b.WriteString(fn.text)
		res.Funcs = append(res.Funcs, Func{Name: fn.name, Params: fn.params})
	}
	fmt.Fprintf(&b, "\nend %s\n", ns)

	t.checkUnusedDirectives()

	if len(t.errs) > 0 {
		sort.SliceStable(t.errs, func(i, j int) bool {
			a, b := t.errs[i].Pos, t.errs[j].Pos
			if a.Filename != b.Filename {
				return a.Filename < b.Filename
			}
			if a.Line != b.Line {
				return a.Line < b.Line
			}
			return a.Column < b.Column
		})
		errs := make([]error, len(t.errs))
		for i, e := range t.errs {
			errs[i] = e
		}
		return nil, errors.Join(errs...)
	}
	res.Gen = b.String()
	return res, nil
}

// order sorts the functions so that each function comes after the functions
// that it calls, because Lean requires a definition before its use. A
// recursive function is an error: Lean requires a termination proof.
func (t *translator) order(funcs []*ast.FuncDecl) []*ast.FuncDecl {
	byObj := map[types.Object]*ast.FuncDecl{}
	for _, fd := range funcs {
		byObj[t.info.Defs[fd.Name]] = fd
	}
	const (
		unseen = iota
		active
		done
	)
	state := map[*ast.FuncDecl]int{}
	var out []*ast.FuncDecl
	var visit func(fd *ast.FuncDecl)
	visit = func(fd *ast.FuncDecl) {
		switch state[fd] {
		case done:
			return
		case active:
			t.unsupported(fd, "recursive functions", 3)
			return
		}
		state[fd] = active
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if callee, ok := byObj[t.info.Uses[id]]; ok {
					visit(callee)
				}
			}
			return true
		})
		state[fd] = done
		out = append(out, fd)
	}
	for _, fd := range funcs {
		visit(fd)
	}
	return out
}

// orderStructs sorts the struct types so that each type comes after the
// types of its fields.
func (t *translator) orderStructs(structs []*ast.TypeSpec) []*ast.TypeSpec {
	byObj := map[types.Object]*ast.TypeSpec{}
	for _, s := range structs {
		byObj[t.info.Defs[s.Name]] = s
	}
	seen := map[*ast.TypeSpec]bool{}
	var out []*ast.TypeSpec
	var visit func(s *ast.TypeSpec)
	visit = func(s *ast.TypeSpec) {
		if seen[s] {
			return
		}
		seen[s] = true
		ast.Inspect(s.Type, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if dep, ok := byObj[t.info.Uses[id]]; ok {
					visit(dep)
				}
			}
			return true
		})
		out = append(out, s)
	}
	for _, s := range structs {
		visit(s)
	}
	return out
}

func (t *translator) structDecl(s *ast.TypeSpec) string {
	obj := t.info.Defs[s.Name].(*types.TypeName)
	st := obj.Type().Underlying().(*types.Struct)
	var b strings.Builder
	fmt.Fprintf(&b, "/-- `type %s struct` -/\n", s.Name.Name)
	fmt.Fprintf(&b, "structure %s where\n", leanName(s.Name.Name))
	for i := 0; i < st.NumFields(); i++ {
		f := st.Field(i)
		if f.Embedded() {
			t.unsupported(s, "embedded fields", 6)
			continue
		}
		ty := t.leanType(f.Type(), s)
		fmt.Fprintf(&b, "  %s : %s := %s\n", leanName(f.Name()), ty, t.zero(f.Type(), s))
	}
	b.WriteString("  deriving Repr, DecidableEq, Inhabited\n")
	return b.String()
}

// checkUnusedDirectives reports //lean: comments that the translator did not
// read, for example a contract in the wrong place.
func (t *translator) checkUnusedDirectives() {
	for _, f := range t.files {
		for _, g := range f.Comments {
			if t.used[g] {
				continue
			}
			for _, c := range g.List {
				if strings.HasPrefix(c.Text, "//lean:") {
					t.errorf(c.Pos(), "//lean: comment is not in the doc comment of a function or directly before a for loop")
				}
			}
		}
	}
}

// pascal makes a Lean module name from a Go package name: my_pkg → MyPkg.
func pascal(s string) string {
	var b strings.Builder
	up := true
	for _, r := range s {
		if r == '_' {
			up = true
			continue
		}
		if up {
			b.WriteString(strings.ToUpper(string(r)))
			up = false
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}
