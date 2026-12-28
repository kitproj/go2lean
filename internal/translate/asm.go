package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

// Functions with no body, as those in assembly.

const noEscapeLine = "//go:noescape"

// hasNoEscape tells if the function has a //go:noescape line of its own.
func hasNoEscape(fd *ast.FuncDecl) bool {
	return fd.Doc != nil && slices.ContainsFunc(fd.Doc.List, func(c *ast.Comment) bool { return c.Text == noEscapeLine })
}

// noEscape tells if the function fd has no body, and a //go:noescape line that
// promises what the body, in assembly, does with the parameter p: "the function
// does not allow any of the pointers passed as arguments to escape into the
// heap or into the values returned from the function". So it can write the
// memory of p, but the memory has no second name after the call. The promise
// says nothing of a uintptr, or of a pointer in the memory of p, so p must be a
// slice of, or a pointer to, values with no pointer in them.
func (t *translator) noEscape(fd *ast.FuncDecl, p *types.Var) bool {
	if fd.Body != nil || !hasNoEscape(fd) {
		return false
	}
	switch u := p.Type().Underlying().(type) {
	case *types.Slice:
		return noPointer(u.Elem())
	case *types.Pointer:
		return noPointer(u.Elem())
	}
	return false
}

// noPointer tells if a value of type ty is numbers and booleans only.
func noPointer(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsNumeric|types.IsBoolean) != 0 && u.Kind() != types.Uintptr
	case *types.Array:
		return noPointer(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if !noPointer(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// lowerAsm gives a body to each function with no body that has
// //lean:trusted: a call of a new function, with no body and the same
// signature. So
//
//	//go:noescape
//	//lean:trusted
//	func block(dst []byte) int
//
// is the same to go2lean as a trusted function that calls the assembly, and
// the program does not need one: Go does not inline each such function. The
// caller type-checks the result, and calls undo if that fails. undo is nil if
// there is no such function.
func lowerAsm(files []*ast.File) (undo func()) {
	names := map[string]bool{}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				names[id.Name] = true
			}
			return true
		})
	}
	var fds []*ast.FuncDecl
	decls := map[*ast.File][]ast.Decl{}
	for _, file := range files {
		old := file.Decls
		for _, d := range old {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body != nil || fd.Recv != nil || fd.Type.TypeParams != nil || !docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			at := fd.End()
			ident := func(name string) *ast.Ident { return &ast.Ident{NamePos: at, Name: name} }
			call := &ast.CallExpr{Lparen: at, Rparen: at}
			params, named := &ast.FieldList{}, true
			for _, field := range fd.Type.Params.List {
				named = named && len(field.Names) > 0
				for _, id := range field.Names {
					named = named && id.Name != "_"
					call.Args = append(call.Args, ident(id.Name))
					params.List = append(params.List, &ast.Field{Type: field.Type})
				}
				if _, ok := field.Type.(*ast.Ellipsis); ok {
					call.Ellipsis = at
				}
			}
			if !named {
				continue // an error later: a function with no body
			}
			name := fd.Name.Name + "Asm"
			for names[name] {
				name += "_"
			}
			names[name] = true
			call.Fun = ident(name)
			asm := &ast.FuncDecl{Name: ident(name), Type: &ast.FuncType{Func: at, Params: params}}
			var body ast.Stmt = &ast.ExprStmt{X: call}
			if fd.Type.Results.NumFields() > 0 {
				body = &ast.ReturnStmt{Return: at, Results: []ast.Expr{call}}
				asm.Type.Results = &ast.FieldList{}
				for _, field := range fd.Type.Results.List {
					for range max(1, len(field.Names)) {
						asm.Type.Results.List = append(asm.Type.Results.List, &ast.Field{Type: field.Type})
					}
				}
			}
			if hasNoEscape(fd) {
				asm.Doc = &ast.CommentGroup{List: []*ast.Comment{{Slash: at, Text: noEscapeLine}}}
			}
			fd.Body = &ast.BlockStmt{Lbrace: at, List: []ast.Stmt{body}, Rbrace: at}
			fds = append(fds, fd)
			if decls[file] == nil {
				decls[file] = old
			}
			file.Decls = append(slices.Clip(file.Decls), asm)
		}
	}
	if fds == nil {
		return nil
	}
	return func() {
		for file, old := range decls {
			file.Decls = old
		}
		for _, fd := range fds {
			fd.Body = nil
		}
	}
}

// elementPointers gives the expressions &x[i] in the calls of the functions with
// no body: the function can use the elements after x[i], and the model has only
// the one. A //lean:trusted function can have such a call: go2lean takes its body
// to write all of x.
func elementPointers(info *types.Info, files []*ast.File) (at []ast.Expr) {
	asm := map[types.Object]bool{}
	for _, file := range files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body == nil {
				asm[info.Defs[fd.Name]] = true
			}
		}
	}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			if fd, ok := n.(*ast.FuncDecl); ok && docHas(fd.Doc, "//lean:trusted") {
				return false
			}
			call, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			var id *ast.Ident
			switch f := ast.Unparen(call.Fun).(type) {
			case *ast.Ident:
				id = f
			case *ast.SelectorExpr:
				id = f.Sel
			}
			if !asm[info.Uses[id]] {
				return true
			}
			for _, arg := range call.Args {
				if u, ok := ast.Unparen(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
					if _, ok := ast.Unparen(u.X).(*ast.IndexExpr); ok {
						at = append(at, arg)
					}
				}
			}
			return true
		})
	}
	return at
}

// asmMemory gives the results of the //lean:trusted functions with no body that
// can hold memory. Another result, or a variable of the program, can hold the same
// memory, and the model has each result as new memory.
func asmMemory(info *types.Info, files []*ast.File) (at []ast.Expr) {
	for _, file := range files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body != nil || fd.Type.Results == nil || !docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			for _, field := range fd.Type.Results.List {
				ty := info.TypeOf(field.Type)
				if b, ok := ty.Underlying().(*types.Basic); ok && b.Kind() != types.UnsafePointer || noPointer(ty) {
					continue
				}
				at = append(at, field.Type)
			}
		}
	}
	return at
}

// runsAsm tells if fn is a //lean:trusted function that names one with no body.
func (t *translator) runsAsm(fn *types.Func) (found bool) {
	if fn == nil {
		return false
	}
	fd := t.declOf(fn.Origin())
	if fd == nil || fd.Body == nil || !docHas(fd.Doc, "//lean:trusted") {
		return false
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if g, ok := t.info.Uses[id].(*types.Func); ok {
				d := t.declOf(g)
				found = found || d != nil && d.Body == nil
			}
		}
		return !found
	})
	return found
}

// checkAsmVars rejects each package-level variable that an assembly file of the
// package writes: the model takes a variable that no Go code changes as a
// constant. It does not follow an address, so it does not see a write through
// one (LEAQ ·v(SB), AX).
func (t *translator) checkAsmVars() {
	p := t.opts.goPackages[t.opts.sourcePkgPath]
	seen := map[*types.Var]bool{}
	for _, name := range slices.Concat(p.SFiles, p.HFiles) {
		src, err := os.ReadFile(filepath.Join(p.Dir, name))
		if err != nil {
			t.errorf(t.files[0].Pos(), "%v", err)
			continue
		}
		for _, w := range asmWrites(string(src)) {
			v, ok := t.pkg.Scope().Lookup(w.name).(*types.Var)
			if !ok || seen[v] {
				continue
			}
			seen[v] = true
			detail := fmt.Sprintf("the package-level variable %s, which assembly can write (%s:%d): the model does not have the write", w.name, name, w.line)
			if t.scope.skippable(v) {
				t.drop(v, t.fset.Position(v.Pos()), "unsupported: "+detail)
				continue
			}
			t.record(&Error{Pos: t.fset.Position(v.Pos()), Kind: Unsupported, Name: "a package-level variable that assembly can write",
				Msg: "unsupported: " + detail + "\n    Give the assembly a pointer to the value, or have it return the value."})
		}
	}
}

// asmWrite is a name that an instruction can write, and its line.
type asmWrite struct {
	name string
	line int
}

var (
	asmSkip   = regexp.MustCompile(`(?s)/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])+'`)
	asmDefine = regexp.MustCompile(`^\s*#\s*define\s+[\pL_][\pL\pN_]*(\([^)]*\))?`)
	asmLabel  = regexp.MustCompile(`^\s*[\pL_][\pL\pN_]*:`)
	asmStmt   = regexp.MustCompile(`^\s*([A-Z][A-Z0-9.]*)\s+(.*?)[\s\\]*$`)
	asmName   = regexp.MustCompile(`·([\pL_][\pL\pN_]*)(<)?`)
	asmPlace  = regexp.MustCompile(`^\$?[\pL\pN_∕·]+([+-][\pL\pN_]+)*\(SB\)$`)
)

// asmWrites gives the names in an assembly file, other than the static ones
// (name<>), that an instruction can write.
func asmWrites(src string) (out []asmWrite) {
	src = asmSkip.ReplaceAllStringFunc(src, func(s string) string {
		if s[0] == '/' {
			return " " + strings.Repeat("\n", strings.Count(s, "\n"))
		}
		return "0"
	})
	for i, line := range strings.Split(src, "\n") {
		for _, stmt := range strings.Split(asmDefine.ReplaceAllString(line, ""), ";") {
			stmt = asmLabel.ReplaceAllString(stmt, "")
			op, operands := "", []string{stmt}
			if m := asmStmt.FindStringSubmatch(stmt); m != nil {
				op, operands = m[1], asmOperands(m[2])
			}
			for j, o := range operands {
				if op != "" && asmReads(op, o, j == len(operands)-1) {
					continue
				}
				for _, m := range asmName.FindAllStringSubmatch(o, -1) {
					if m[2] == "" {
						out = append(out, asmWrite{m[1], i + 1})
					}
				}
			}
		}
	}
	return out
}

// asmReads tells if the instruction op only reads its operand, or takes its
// address. The assembler of Go has the place that an instruction writes last. A
// form that the function does not know, such as the argument of a macro, is a
// write.
func asmReads(op, operand string, last bool) bool {
	switch {
	case !asmPlace.MatchString(operand):
		return false
	case operand[0] == '$':
		return true
	case op == "DATA" || op == "GLOBL" || strings.HasPrefix(op, "XCHG") || strings.HasPrefix(op, "CMPXCHG"):
		return false
	}
	return !last || strings.HasPrefix(op, "CMP") || strings.HasPrefix(op, "TEST")
}

// asmOperands splits the operands of an instruction.
func asmOperands(s string) (out []string) {
	depth, start := 0, 0
	for i, c := range s {
		switch c {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		case ',':
			if depth == 0 {
				out, start = append(out, strings.TrimSpace(s[start:i])), i+1
			}
		}
	}
	return append(out, strings.TrimSpace(s[start:]))
}
