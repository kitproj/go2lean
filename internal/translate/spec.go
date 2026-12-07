package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"strings"
)

// A contract expression is a Go expression with these differences:
//
//   - Integer arithmetic is on mathematical integers: there is no overflow.
//     An int64 variable x is x.toInt in Lean.
//   - Go / and % truncate toward zero, so they are Int.tdiv and Int.tmod.
//   - In //lean:ensures, result is the result of the function. If the
//     function has more than one unnamed result, they are result0, result1, ….
//     Named results have their names.
//   - == on two conditions is "if and only if".
//
// Contracts cannot call functions.

type directive struct {
	kind string // requires, ensures, invariant, decreases
	text string
	pos  token.Pos
}

// directives reads the //lean: lines of a comment group.
func (t *translator) directives(g *ast.CommentGroup) []directive {
	if g == nil {
		return nil
	}
	var out []directive
	for _, c := range g.List {
		if !strings.HasPrefix(c.Text, "//lean:") {
			continue
		}
		t.used[g] = true
		rest := strings.TrimPrefix(c.Text, "//lean:")
		kind, text, _ := strings.Cut(rest, " ")
		// The expression starts after "//lean:kind ".
		pos := c.Pos() + token.Pos(len("//lean:")+len(kind)+1)
		out = append(out, directive{kind: kind, text: strings.TrimSpace(text), pos: pos})
	}
	return out
}

// contracts reads the //lean:requires and //lean:ensures lines of the
// function's doc comment, and translates them.
func (f *funcCtx) contracts() (requires, ensures []string) {
	t := f.t
	scope := t.info.Scopes[f.fd.Type]

	// The names of the results in contracts.
	res := f.sig.Results()
	resObjs := map[types.Object]string{}
	if res.Len() > 0 && res.At(0).Name() != "" {
		for i := 0; i < res.Len(); i++ {
			r := res.At(i)
			n := f.declare(r, r.Name(), i)
			f.results = append(f.results, r)
			f.resultNames = append(f.resultNames, n)
			resObjs[r] = n
		}
	} else {
		for i := 0; i < res.Len(); i++ {
			name := "result"
			if res.Len() > 1 {
				name = fmt.Sprintf("result%d", i)
			}
			n := f.declare(nil, name, i)
			f.resultNames = append(f.resultNames, n)
			if scope.Lookup(name) != nil {
				// A parameter has this name; contracts cannot name the result.
				continue
			}
			v := types.NewVar(token.NoPos, t.pkg, name, res.At(i).Type())
			scope.Insert(v)
			resObjs[v] = n
		}
	}

	for _, d := range t.directives(f.fd.Doc) {
		switch d.kind {
		case "requires", "ensures":
			s := f.specExpr(d, f.fd.Body.Lbrace, resObjs, false)
			if d.kind == "requires" {
				requires = append(requires, s)
			} else {
				ensures = append(ensures, s)
			}
		default:
			t.errorf(d.pos, "//lean:%s is not permitted on a function; use requires or ensures", d.kind)
		}
	}
	return requires, ensures
}

// loopContracts reads the //lean:invariant and //lean:decreases lines
// directly before a for loop.
func (f *funcCtx) loopContracts(s *ast.ForStmt) (invs []string, dec string) {
	t := f.t
	g := t.commentBefore(s)
	pos := s.Body.Lbrace
	for _, d := range t.directives(g) {
		switch d.kind {
		case "invariant":
			invs = append(invs, f.specExpr(d, pos, nil, false))
		case "decreases":
			if dec != "" {
				t.errorf(d.pos, "a loop can have only one //lean:decreases")
			}
			dec = f.specExpr(d, pos, nil, true)
		default:
			t.errorf(d.pos, "//lean:%s is not permitted on a loop; use invariant or decreases", d.kind)
		}
	}
	if dec == "" {
		t.errorf(s.Pos(), "a for loop needs a //lean:decreases comment, so that the proof shows that it terminates")
		dec = "0"
	}
	return invs, dec
}

// commentBefore finds the comment group that ends on the line before n.
func (t *translator) commentBefore(n ast.Node) *ast.CommentGroup {
	p := t.fset.Position(n.Pos())
	for _, file := range t.files {
		if t.fset.Position(file.Pos()).Filename != p.Filename {
			continue
		}
		for _, g := range file.Comments {
			if t.fset.Position(g.End()).Line == p.Line-1 {
				return g
			}
		}
	}
	return nil
}

// specExpr parses, type-checks and translates one contract expression.
// If measure is true, the expression is an integer termination measure and
// the result is a Nat; else it is a condition and the result is a Prop.
func (f *funcCtx) specExpr(d directive, scopePos token.Pos, resObjs map[types.Object]string, measure bool) string {
	t := f.t
	e, err := parser.ParseExpr(d.text)
	if err != nil {
		msg := err.Error()
		if el, ok := err.(scanner.ErrorList); ok && len(el) > 0 {
			msg = el[0].Msg
		}
		return t.errorf(d.pos, "//lean:%s: %s", d.kind, msg)
	}
	info := &types.Info{
		Types:      map[ast.Expr]types.TypeAndValue{},
		Uses:       map[*ast.Ident]types.Object{},
		Selections: map[*ast.SelectorExpr]*types.Selection{},
	}
	if err := types.CheckExpr(t.fset, t.pkg, scopePos, e, info); err != nil {
		msg := err.Error()
		if te, ok := err.(types.Error); ok {
			msg = te.Msg
		}
		return t.errorf(d.pos, "//lean:%s: %s", d.kind, msg)
	}
	sc := &specCtx{f: f, info: info, res: resObjs, d: d}
	v := sc.expr(e)
	if measure {
		if v.kind != kInt {
			return t.errorf(d.pos, "//lean:decreases needs an integer expression")
		}
		return atom(v.s) + ".toNat"
	}
	if v.kind != kProp {
		return t.errorf(d.pos, "//lean:%s needs a condition", d.kind)
	}
	return v.s
}

type specKind int

const (
	kProp specKind = iota
	kInt
	kOther
)

type specVal struct {
	s    string
	kind specKind
}

type specCtx struct {
	f    *funcCtx
	info *types.Info
	res  map[types.Object]string
	d    directive
}

func (c *specCtx) errorf(format string, args ...any) specVal {
	return specVal{s: c.f.t.errorf(c.d.pos, "//lean:"+c.d.kind+": "+format, args...), kind: kOther}
}

// typed gives a variable or field of Go type ty as a contract value.
func (c *specCtx) typed(s string, ty types.Type) specVal {
	switch {
	case isBool(ty):
		return specVal{s: "(" + s + " = true)", kind: kProp}
	case isSigned(ty):
		return specVal{s: s + ".toInt", kind: kInt}
	case isInteger(ty):
		return specVal{s: "(" + s + ".toNat : Int)", kind: kInt}
	}
	return specVal{s: s, kind: kOther}
}

func (c *specCtx) expr(e ast.Expr) specVal {
	tv := c.info.Types[e]
	if tv.Value != nil {
		switch tv.Value.Kind() {
		case constant.Bool:
			if constant.BoolVal(tv.Value) {
				return specVal{s: "True", kind: kProp}
			}
			return specVal{s: "False", kind: kProp}
		case constant.Int:
			s := tv.Value.ExactString()
			if strings.HasPrefix(s, "-") {
				s = "(" + s + ")"
			}
			return specVal{s: s, kind: kInt}
		}
		return c.errorf("unsupported constant")
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return c.expr(e.X)
	case *ast.Ident:
		obj := c.info.Uses[e]
		if n, ok := c.res[obj]; ok {
			return c.typed(n, obj.Type())
		}
		if n, ok := c.f.names[obj]; ok {
			return c.typed(n, obj.Type())
		}
		return c.errorf("unknown name %s", e.Name)
	case *ast.SelectorExpr:
		sel, ok := c.info.Selections[e]
		if !ok || sel.Kind() != types.FieldVal {
			return c.errorf("unsupported selector")
		}
		x := c.expr(e.X)
		return c.typed(atom(x.s)+"."+leanName(e.Sel.Name), sel.Type())
	case *ast.UnaryExpr:
		x := c.expr(e.X)
		switch {
		case e.Op == token.NOT && x.kind == kProp:
			return specVal{s: "(¬ " + atom(x.s) + ")", kind: kProp}
		case e.Op == token.SUB && x.kind == kInt:
			return specVal{s: "(-" + atom(x.s) + ")", kind: kInt}
		case e.Op == token.ADD && x.kind == kInt:
			return x
		}
		return c.errorf("unsupported operator %s", e.Op)
	case *ast.BinaryExpr:
		x, y := c.expr(e.X), c.expr(e.Y)
		switch e.Op {
		case token.LAND, token.LOR:
			if x.kind != kProp || y.kind != kProp {
				return c.errorf("%s needs conditions", e.Op)
			}
			op := " ∧ "
			if e.Op == token.LOR {
				op = " ∨ "
			}
			return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
		case token.EQL, token.NEQ:
			switch {
			case x.kind == kProp && y.kind == kProp:
				s := "(" + atom(x.s) + " ↔ " + atom(y.s) + ")"
				if e.Op == token.NEQ {
					s = "(¬ " + s + ")"
				}
				return specVal{s: s, kind: kProp}
			case x.kind == y.kind:
				op := " = "
				if e.Op == token.NEQ {
					op = " ≠ "
				}
				return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
			}
			return c.errorf("== needs two values of the same kind")
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers", e.Op)
			}
			op := map[token.Token]string{token.LSS: " < ", token.LEQ: " ≤ ", token.GTR: " > ", token.GEQ: " ≥ "}[e.Op]
			return specVal{s: "(" + atom(x.s) + op + atom(y.s) + ")", kind: kProp}
		case token.ADD, token.SUB, token.MUL:
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers", e.Op)
			}
			return specVal{s: "(" + atom(x.s) + " " + e.Op.String() + " " + atom(y.s) + ")", kind: kInt}
		case token.QUO, token.REM:
			if x.kind != kInt || y.kind != kInt {
				return c.errorf("%s needs integers", e.Op)
			}
			fn := "Int.tdiv"
			if e.Op == token.REM {
				fn = "Int.tmod"
			}
			return specVal{s: "(" + fn + " " + atom(x.s) + " " + atom(y.s) + ")", kind: kInt}
		}
		return c.errorf("unsupported operator %s", e.Op)
	case *ast.CallExpr:
		return c.errorf("contracts cannot call functions")
	}
	return c.errorf("unsupported expression")
}
