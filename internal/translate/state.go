package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// The types with state: strings.Builder and bytes.Buffer
// (lean/Go2Lean/State.lean).
//
// A method that writes the receiver gives the new receiver after its
// results, as a function that writes a slice parameter does, and the caller
// takes it back (callWithWriteBack). So these calls are in-out calls: see
// inoutArgs. fmt.Fprint, Fprintln and Fprintf write the buffer too, with the
// text of fmt.Sprintf (the model does not know it).

// stateOp is a call of a method of strings.Builder or bytes.Buffer, or of
// fmt.Fprint* with one of them as the writer.
type stateOp struct {
	typ    string   // "Builder" or "Buffer"
	method string   // the method, or "Fprint", "Fprintln" or "Fprintf"
	recv   ast.Expr // the receiver: a value, or a pointer if ptr
	ptr    bool     // recv has a pointer type
	write  bool     // the call writes the buffer
	args   []ast.Expr
}

// stateNamed tells if ty is strings.Builder or bytes.Buffer, or a pointer
// to one of them.
func stateNamed(ty types.Type) (typ string, ptr bool, ok bool) {
	path, name, ptr := sysNamed(ty)
	switch path + "." + name {
	case "strings.Builder":
		return "Builder", ptr, true
	case "bytes.Buffer":
		return "Buffer", ptr, true
	}
	return "", false, false
}

// stateWriteMethods and stateReadMethods are the methods that the models have.
var stateWriteMethods = map[string]map[string]bool{
	"Builder": {"WriteString": true, "WriteByte": true, "WriteRune": true, "Write": true, "Reset": true, "Grow": true},
	"Buffer":  {"WriteString": true, "WriteByte": true, "WriteRune": true, "Write": true, "Reset": true, "Grow": true},
}

var stateReadMethods = map[string]map[string]bool{
	"Builder": {"String": true, "Len": true},
	"Buffer":  {"String": true, "Len": true, "Bytes": true},
}

// stateOpOf gives the operation of a call of a method of strings.Builder or
// bytes.Buffer that the models have, or of fmt.Fprint* on one of them.
func (t *translator) stateOpOf(c *ast.CallExpr) *stateOp {
	if isPkgFunc(t.info, c, "fmt", "Fprint") || isPkgFunc(t.info, c, "fmt", "Fprintln") || isPkgFunc(t.info, c, "fmt", "Fprintf") {
		if len(c.Args) == 0 {
			return nil
		}
		w := ast.Unparen(c.Args[0])
		if u, ok := w.(*ast.UnaryExpr); ok && u.Op == token.AND {
			if typ, ptr, ok := stateNamed(t.info.Types[u.X].Type); ok && !ptr {
				return &stateOp{typ: typ, method: t.callee(c).Name(), recv: u.X, write: true, args: c.Args[1:]}
			}
			return nil
		}
		if typ, ptr, ok := stateNamed(t.info.Types[w].Type); ok && ptr {
			return &stateOp{typ: typ, method: t.callee(c).Name(), recv: w, ptr: true, write: true, args: c.Args[1:]}
		}
		return nil
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	s := t.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 {
		return nil
	}
	typ, ptr, ok := stateNamed(t.info.Types[sel.X].Type)
	if !ok {
		return nil
	}
	name := sel.Sel.Name
	switch {
	case stateWriteMethods[typ][name]:
		return &stateOp{typ: typ, method: name, recv: sel.X, ptr: ptr, write: true, args: c.Args}
	case stateReadMethods[typ][name]:
		return &stateOp{typ: typ, method: name, recv: sel.X, ptr: ptr, args: c.Args}
	}
	return nil
}

// stateWrite gives the operation if the call writes a buffer or a builder.
func (t *translator) stateWrite(c *ast.CallExpr) *stateOp {
	if op := t.stateOpOf(c); op != nil && op.write {
		return op
	}
	return nil
}

// stateFunc gives the Lean model of an operation.
func (op *stateOp) stateFunc() string {
	s := "Std." + strings.ToLower(op.typ) + op.method
	if op.write && op.ptr {
		s += "P"
	}
	return s
}

// stateCall translates a call that writes a buffer to a GoM term: the
// results, and then the new receiver.
func (f *funcCtx) stateCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	op := t.stateWrite(c)
	if op == nil {
		return "", false
	}
	s := op.stateFunc() + " " + atom(f.value(op.recv))
	switch op.method {
	case "Fprint", "Fprintln", "Fprintf":
		args := op.args
		if op.method == "Fprintf" {
			if len(args) == 0 {
				return t.unsupported(c, "this call of fmt.Fprintf"), true
			}
			s += " " + atom(f.valueAs(args[0], types.Typ[types.String]))
			args = args[1:]
		}
		if c.Ellipsis.IsValid() {
			last := args[len(args)-1]
			return s + " (" + f.sysOutArgs(args[:len(args)-1]) + " ++ [fmtOpaque " + atom(f.value(last)) + "])", true
		}
		return s + " " + f.sysOutArgs(args), true
	}
	sig, _ := t.info.Types[c.Fun].Type.(*types.Signature)
	if sig != nil {
		for i, a := range c.Args {
			if i < sig.Params().Len() {
				s += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
		}
	}
	return s, true
}

// stateRead translates a call of a method that reads a buffer or a builder,
// such as b.String() and b.Len(). A pointer receiver is read through the
// pointer.
func (f *funcCtx) stateRead(c *ast.CallExpr) (string, bool) {
	op := f.t.stateOpOf(c)
	if op == nil || op.write {
		return "", false
	}
	recv := f.value(op.recv)
	if op.typ == "Buffer" && op.method == "String" && op.ptr {
		// A nil *bytes.Buffer prints as "<nil>".
		return "(Std.bufferStringP " + atom(recv) + ")", true
	}
	if op.ptr {
		recv = f.deref(recv)
	}
	return "(Std." + strings.ToLower(op.typ) + op.method + " " + atom(recv) + ")", true
}

// stateCopies records an error for a copy of a strings.Builder or a
// bytes.Buffer value: Go panics at the next write of a copied Builder, and a
// copied Buffer shares the bytes of the original, which the model does not
// have. A value is only a receiver (b.WriteString), the operand of & as the
// writer of fmt.Fprint*, or a field.
func (t *translator) stateCopies(body ast.Node) {
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		e, ok := n.(ast.Expr)
		if !ok || len(stack) < 2 {
			return true
		}
		switch e.(type) {
		case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr, *ast.IndexExpr:
		default:
			return true
		}
		if tv, ok := t.info.Types[e]; !ok || !tv.IsValue() {
			return true
		}
		typ, ptr, ok := stateNamed(t.info.Types[e].Type)
		if !ok || ptr {
			return true
		}
		switch p := stack[len(stack)-2].(type) {
		case *ast.SelectorExpr:
			if p.X == e {
				return true // b.WriteString, or a field path
			}
		case *ast.UnaryExpr:
			if p.Op == token.AND {
				return true // &b: checked where it is used
			}
		case *ast.ParenExpr:
			return true
		case *ast.ValueSpec, *ast.Field:
			return true // the declaration
		}
		t.unsupported(e, "a copy of a "+map[string]string{"Builder": "strings.Builder", "Buffer": "bytes.Buffer"}[typ]+" value (use a pointer, or call its methods)")
		return true
	})
}
