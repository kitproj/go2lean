package translate

import (
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// thirdNodes is a package with two nodes that must not have one slice.
const thirdNodes = "package k\n\n//lean:heap\ntype Node struct {\n\tB    []byte\n\tN    int\n\tNext *Node\n}\n\nvar top *Node\n\n//lean:ensures true\nfunc Set(p *Node) { top = p }\n\n//lean:ensures true\nfunc Top() *Node { return top }\n\n//lean:requires len(b) > 0\n//lean:may_panic\n//lean:ensures r == 1\nfunc F(b []byte) (r byte) {\n\tb[0] = 1\n\tif top != nil && len(top.B) > 0 {\n\t\ttop.B[0] = 2\n\t}\n\treturn b[0]\n}\n\n//lean:may_panic\n//lean:ensures r == 1\nfunc Two(p, q *Node) (r byte) {\n\tif p == nil || q == nil || p == q || len(p.B) == 0 || len(q.B) == 0 {\n\t\treturn 1\n\t}\n\tp.B[0] = 1\n\tq.B[0] = 2\n\treturn p.B[0]\n}\n"

// TestThirdPackage has a string that unsafe made of a slice, or a node, that goes through a variable
// of a package h, or of a package x, to the package k that is checked, or back to it (issue #1775).
func TestThirdPackage(t *testing.T) {
	for _, tc := range []struct {
		name, k, app, h, x string
		bad                bool
	}{
		{"string: put get", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() bool { b := []byte{5}; h.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", true},
		{"string: var", indirectText + "\nfunc Pull() { SetS(h.Cur) }\n", "func T() bool { b := []byte{5}; h.Cur = unsafe.String(&b[0], 1); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", true},
		{"string: var inode: k, put", indirectText + "\nfunc Pull() { SetS(h.Cur) }\n", "func T() bool { b := []byte{5}; h.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", true},
		{"string: other importer", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() bool { b := []byte{5}; x.Go(b); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "func Go(b []byte) { h.Put(unsafe.String(&b[0], 1)) }", true},
		{"string: other importer, mainode: only", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() { k.Pull() }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "func Go(b []byte) { h.Put(unsafe.String(&b[0], 1)) }", true},
		{"string: any with method", indirectText + "\nfunc Pull() { SetS(h.V.(interface{ Get() string }).Get()) }\n", "type g struct{ b []byte }\n\nfunc (g g) Get() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() bool { b := []byte{5}; h.V = g{b}; k.Pull(); return k.F(b) }", "var V any", "", true},
		{"string: iface var", indirectText + "\nfunc Pull() { SetS(h.V.Get()) }\n", "type g struct{ b []byte }\n\nfunc (g g) Get() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() bool { b := []byte{5}; h.V = g{b}; k.Pull(); return k.F(b) }", "type G interface{ Get() string }\n\nvar V G", "", true},
		{"string: func var", indirectText + "\nfunc Pull() { SetS(h.V()) }\n", "func T() bool { b := []byte{5}; h.V = func() string { return unsafe.String(&b[0], 1) }; k.Pull(); return k.F(b) }", "var V func() string", "", true},
		{"string: chainode: h1", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() bool { b := []byte{5}; x.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "func Get() string { return x.Get() }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", true},
		{"string: chainode: h1 push", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() bool { b := []byte{5}; x.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "func Put(s string) { h.Put(s) }", true},
		{"string: struct ptr", indirectText + "\nfunc Pull() { SetS(h.C.S) }\n", "func T() bool { b := []byte{5}; h.C.S = unsafe.String(&b[0], 1); k.Pull(); return k.F(b) }", "type Cfg struct{ S string }\n\nvar C = &Cfg{}", "", true},
		{"string: map", indirectText + "\nfunc Pull() { SetS(h.M[1]) }\n", "func T() bool { b := []byte{5}; h.M[1] = unsafe.String(&b[0], 1); k.Pull(); return k.F(b) }", "var M = map[int]string{}", "", true},
		{"string: log prefix", indirectText + "\nfunc Pull() { SetS(log.Prefix()) }\n", "func T() bool { b := []byte{5}; log.SetPrefix(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "", "", true},
		{"string: os args", indirectText + "\nfunc Pull() { SetS(os.Args[0]) }\n", "func T() bool { b := []byte{5}; os.Args[0] = unsafe.String(&b[0], 1); k.Pull(); return k.F(b) }", "", "", true},
		{"string: fill", indirectText + "\nfunc Pull() { var s string; h.Fill(&s); SetS(s) }\n", "func T() bool { b := []byte{5}; h.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }\n\nfunc Fill(p *string) { *p = Cur }", "", true},
		{"string: callback", indirectText + "\nfunc Pull() { h.Each(SetS) }\n", "func T() bool { b := []byte{5}; h.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }\n\nfunc Each(f func(string)) { f(Cur) }", "", true},
		{"string: verified get", indirectText + "\n//lean:may_panic\n//lean:ensures true\nfunc Pull() { SetS(h.Get()) }\n", "func T() bool { b := []byte{5}; h.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", true},
		{"string: ok copy", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() bool { b := []byte{5}; h.Put(string(b)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", false},
		{"string: ok read only", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() { b := []byte{5}; println(unsafe.String(&b[0], 1)); h.Put(\"x\"); k.Pull() }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", false},
		{"string: ok h not used for text", indirectText + "\nfunc Pull() { SetS(string(h.N())) }\n", "func T() bool { b := []byte{5}; h.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }\n\nfunc N() []byte { return nil }", "", false},
		{"string: ok no unsafe", indirectText + "\nfunc Pull() { SetS(h.Get()) }\n", "func T() { h.Put(\"x\"); k.Pull() }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", false},
		{"node: any vars", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.A = x; h.B = y; h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: map", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.M[0] = x; h.M[1] = y; h.Do(); k.Set(x); return k.Two(x, y) }", "var M = map[int]any{}\n\nfunc Do() { reflect.ValueOf(M[0]).Elem().Set(reflect.ValueOf(M[1]).Elem()) }", "", true},
		{"node: slice append", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.M = append(h.M, x, y); h.Do(); k.Set(x); return k.Two(x, y) }", "var M []any\n\nfunc Do() { reflect.ValueOf(M[0]).Elem().Set(reflect.ValueOf(M[1]).Elem()) }", "", true},
		{"node: chan", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.C <- x; h.C <- y; h.Do(); k.Set(x); return k.Two(x, y) }", "var C = make(chan any, 2)\n\nfunc Do() { reflect.ValueOf(<-C).Elem().Set(reflect.ValueOf(<-C).Elem()) }", "", true},
		{"node: atomic", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.A.Store(x); h.B.Store(y); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B atomic.Value\n\nfunc Do() { reflect.ValueOf(A.Load()).Elem().Set(reflect.ValueOf(B.Load()).Elem()) }", "", true},
		{"node: sync.Map", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.M.Store(0, x); h.M.Store(1, y); h.Do(); k.Set(x); return k.Two(x, y) }", "var M sync.Map\n\nfunc Do() { a, _ := M.Load(0); b, _ := M.Load(1); reflect.ValueOf(a).Elem().Set(reflect.ValueOf(b).Elem()) }", "", true},
		{"node: func var", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.F = func() (any, any) { return x, y }; h.Do(); k.Set(x); return k.Two(x, y) }", "var F func() (any, any)\n\nfunc Do() { a, b := F(); reflect.ValueOf(a).Elem().Set(reflect.ValueOf(b).Elem()) }", "", true},
		{"node: iface var", thirdNodes, "type g struct{ x, y *k.Node }\n\nfunc (g g) Get() (any, any) { return g.x, g.y }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.G = g{x, y}; h.Do(); k.Set(x); return k.Two(x, y) }", "var G interface{ Get() (any, any) }\n\nfunc Do() { a, b := G.Get(); reflect.ValueOf(a).Elem().Set(reflect.ValueOf(b).Elem()) }", "", true},
		{"node: iface var, empty type", thirdNodes, "var gx, gy *k.Node\n\ntype g struct{}\n\nfunc (g g) Get() (any, any) { return gx, gy }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; gx, gy = x, y; h.G = g{}; h.Do(); k.Set(x); return k.Two(x, y) }", "var G interface{ Get() (any, any) }\n\nfunc Do() { a, b := G.Get(); reflect.ValueOf(a).Elem().Set(reflect.ValueOf(b).Elem()) }", "", true},
		{"node: func var, no capture", thirdNodes, "var gx, gy *k.Node\n\nfunc get() (any, any) { return gx, gy }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; gx, gy = x, y; h.F = get; h.Do(); k.Set(x); return k.Two(x, y) }", "var F func() (any, any)\n\nfunc Do() { a, b := F(); reflect.ValueOf(a).Elem().Set(reflect.ValueOf(b).Elem()) }", "", true},
		{"node: map alias", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; m := h.M; m[0] = x; m[1] = y; h.Do(); k.Set(x); return k.Two(x, y) }", "var M = map[int]any{}\n\nfunc Do() { reflect.ValueOf(M[0]).Elem().Set(reflect.ValueOf(M[1]).Elem()) }", "", true},
		{"node: map from func", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; m := h.All(); m[0] = x; m[1] = y; h.Do(); k.Set(x); return k.Two(x, y) }", "var m = map[int]any{}\n\nfunc All() map[int]any { return m }\n\nfunc Do() { reflect.ValueOf(m[0]).Elem().Set(reflect.ValueOf(m[1]).Elem()) }", "", true},
		{"node: addr", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; p, q := &h.A, &h.B; *p = x; *q = y; h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: field", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.S.A = x; h.S.B = y; h.Do(); k.Set(x); return k.Two(x, y) }", "var S struct{ A, B any }\n\nfunc Do() { reflect.ValueOf(S.A).Elem().Set(reflect.ValueOf(S.B).Elem()) }", "", true},
		{"node: ptr to struct", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; s := h.S; s.A = x; s.B = y; h.Do(); k.Set(x); return k.Two(x, y) }", "type T struct{ A, B any }\n\nvar S = &T{}\n\nfunc Do() { reflect.ValueOf(S.A).Elem().Set(reflect.ValueOf(S.B).Elem()) }", "", true},
		{"node: panic", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.Try(func() { panic([2]any{x, y}) }); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Try(f func()) { defer func() { p := recover().([2]any); A, B = p[0], p[1] }(); f() }\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: helper any", thirdNodes, "func put(a, b any) { h.A, h.B = a, b }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; put(x, y); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: helper any, no node named", thirdNodes, "var ga, gb any\n\nfunc put() { h.A, h.B = ga, gb }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; ga, gb = x, y; put(); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: generic atomic", thirdNodes, "func T() byte { var a any; x, y := &k.Node{}, &k.Node{B: []byte{0}}; a = x; h.P.Store(&a); h.Do(); k.Set(x); return k.Two(x, y) }", "var P atomic.Pointer[any]\n\nvar B any\n\nfunc Do() { reflect.ValueOf(*P.Load()).Elem().SetZero() }", "", true},
		{"node: var init", thirdNodes, "var x, y = &k.Node{}, &k.Node{B: []byte{0}}\n\nvar _ = put()\n\nfunc put() int { h.A, h.B = x, y; return 1 }\n\nfunc T() byte { h.Do(); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: two thirds", thirdNodes, "func T() byte { x1, y := &k.Node{}, &k.Node{B: []byte{0}}; x.A, x.B = x1, y; h.Do(); k.Set(x1); return k.Two(x1, y) }", "func Do() { reflect.ValueOf(x.A).Elem().Set(reflect.ValueOf(x.B).Elem()) }", "var A, B any", true},
		{"node: ok logger", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.L.Info(\"x\"); h.Do(); k.Set(x); return k.Two(x, y) }", "type Lg interface{ Info(s string) }\n\ntype lg struct{}\n\nfunc (lg) Info(string) {}\n\nvar L Lg = lg{}\n\nfunc Do() { _ = reflect.TypeOf(1) }", "", true},
		{"node: ok int var", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.N = 1; h.E = nil; h.Do(); k.Set(x); return k.Two(x, y) }", "var N int\n\nvar E error\n\nfunc Do() { _ = reflect.TypeOf(1) }", "", false},
		{"node: ok any int", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.A = 1; h.A = \"s\"; h.Do(); k.Set(x); return k.Two(x, y) }", "var A any\n\nfunc Do() { _ = reflect.TypeOf(1) }", "", false},
		{"node: ok no reflect", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.A = x; h.B = y; h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() {}", "", false},
		{"node: ok own map", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; m := map[int]any{}; m[0] = x; _ = m; h.Do(); k.Set(x); return k.Two(x, y) }", "func Do() { _ = reflect.TypeOf(1) }", "", false},
		{"node: ok own struct", thirdNodes, "type S struct{ v any; p *k.Node }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; s := &S{}; s.p = x; _ = s; h.Do(); k.Set(x); return k.Two(x, y) }", "func Do() { _ = reflect.TypeOf(1) }", "", false},
		{"node: in k", thirdNodes, "func T() byte { x, y := &Node{}, &Node{B: []byte{0}}; h.A = x; h.B = y; h.Do(); Set(x); return Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"string: trusted pull", indirectText + "\n//lean:trusted\nfunc Pull() { last = h.Get() }\n", "func T() bool { b := []byte{5}; h.Put(unsafe.String(&b[0], 1)); k.Pull(); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "", true},
		{"string: app pulls", indirectText, "func T() bool { b := []byte{5}; x.Go(b); k.SetS(h.Get()); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "func Go(b []byte) { h.Put(unsafe.String(&b[0], 1)) }", true},
		{"string: app pulls inode: method", indirectText + "\ntype G interface{ Get() string }\n\n//lean:may_panic\nfunc Each(g G) { SetS(g.Get()) }\n", "type g struct{}\n\nfunc (g) Get() string { return h.Get() }\n\nfunc T() bool { b := []byte{5}; x.Go(b); k.Each(g{}); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "func Go(b []byte) { h.Put(unsafe.String(&b[0], 1)) }", true},
		{"string: app pulls log", indirectText, "func T() bool { b := []byte{5}; x.Go(b); k.SetS(log.Prefix()); return k.F(b) }", "", "func Go(b []byte) { log.SetPrefix(unsafe.String(&b[0], 1)) }", true},
		{"string: ok app pulls", indirectText, "func T() bool { b := []byte{5}; x.Go(b); k.SetS(h.Get()); return k.F(b) }", "var Cur string\n\nfunc Put(s string) { Cur = s }\n\nfunc Get() string { return Cur }", "func Go(b []byte) { h.Put(string(b)) }", false},
		{"node: from mk", thirdNodes, "func mk(x *k.Node) any { return x }\n\nfunc put(x, y *k.Node) { h.A = mk(x); h.B = mk(y) }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; put(x, y); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: mk, other body", thirdNodes, "var gx, gy *k.Node\n\nfunc mkx() any { return gx }\n\nfunc mky() any { return gy }\n\nfunc put() { h.A = mkx(); h.B = mky() }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; gx, gy = x, y; put(); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: mk, other package", thirdNodes, "var gx, gy *k.Node\n\nfunc Mkx() any { return gx }\n\nfunc Mky() any { return gy }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; gx, gy = x, y; h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "func Put() { h.A = app.Mkx(); h.B = app.Mky() }", true},
		{"node: use iface", thirdNodes, "var gx, gy *k.Node\n\ntype g struct{}\n\nfunc (g g) Get() (any, any) { return gx, gy }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; gx, gy = x, y; h.Use(g{}); h.Do(); k.Set(x); return k.Two(x, y) }", "type G interface{ Get() (any, any) }\n\nvar v G\n\nfunc Use(g G) { v = g }\n\nfunc Do() { a, b := v.Get(); reflect.ValueOf(a).Elem().Set(reflect.ValueOf(b).Elem()) }", "", true},
		{"node: use func", thirdNodes, "var gx, gy *k.Node\n\nfunc get() (any, any) { return gx, gy }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; gx, gy = x, y; h.Use(get); h.Do(); k.Set(x); return k.Two(x, y) }", "var v func() (any, any)\n\nfunc Use(f func() (any, any)) { v = f }\n\nfunc Do() { a, b := v(); reflect.ValueOf(a).Elem().Set(reflect.ValueOf(b).Elem()) }", "", true},
		{"node: callback", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.Each(func(f func(any)) { f(x); f(y) }); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Each(g func(func(any))) { g(func(v any) { A, B = B, v }) }\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: local func value", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; f := h.Put; f(x); f(y); h.Do(); k.Set(x); return k.Two(x, y) }", "var A, B any\n\nfunc Put(v any) { A, B = B, v }\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", "", true},
		{"node: copy", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; copy(h.M, []any{x, y}); h.Do(); k.Set(x); return k.Two(x, y) }", "var M = make([]any, 2)\n\nfunc Do() { reflect.ValueOf(M[0]).Elem().Set(reflect.ValueOf(M[1]).Elem()) }", "", true},
		{"node: append spare", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; _ = append(h.M[:0], x, y); h.Do(); k.Set(x); return k.Two(x, y) }", "var M = make([]any, 2)\n\nfunc Do() { reflect.ValueOf(M[0]).Elem().Set(reflect.ValueOf(M[1]).Elem()) }", "", true},
		{"node: error", thirdNodes, "type e struct{ p *k.Node }\n\nfunc (e) Error() string { return \"\" }\n\nfunc (v e) P() any { return v.p }\n\nfunc T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.E1, h.E2 = e{x}, e{y}; h.Do(); k.Set(x); return k.Two(x, y) }", "var E1, E2 error\n\ntype p interface{ P() any }\n\nfunc Do() { reflect.ValueOf(E1.(p).P()).Elem().Set(reflect.ValueOf(E2.(p).P()).Elem()) }", "", true},
		{"node: ok local sync.Map", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; var m sync.Map; m.Store(0, x); h.Do(); k.Set(x); return k.Two(x, y) }", "func Do() { _ = reflect.TypeOf(1) }", "", false},
		{"node: ok writer", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; h.S = &bytes.Buffer{}; h.L = h.New(); h.Do(); k.Set(x); return k.Two(x, y) }", "var S io.Writer\n\nvar L Lg\n\ntype Lg interface{ Info(s string) }\n\ntype lg struct{}\n\nfunc (lg) Info(string) {}\n\nfunc New() Lg { return lg{} }\n\nfunc Do() { _ = reflect.TypeOf(1) }", "", false},
		{"node: ok repanic", thirdNodes, "func T() (q byte) { x, y := &k.Node{}, &k.Node{B: []byte{0}}; defer func() { if r := recover(); r != nil { panic(r) } }(); h.Do(); k.Set(x); return k.Two(x, y) }", "func Do() { _ = reflect.TypeOf(1) }", "", false},
		{"node: ok print", thirdNodes, "func T() byte { x, y := &k.Node{}, &k.Node{B: []byte{0}}; fmt.Println(1, y.B[0], x != nil); h.Do(); k.Set(x); return k.Two(x, y) }", "func Do() { _ = reflect.TypeOf(1) }", "", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"go.mod": "module m\n\ngo 1.24\n"}
			add := func(name, src string) {
				if src == "" {
					return
				}
				imports := ""
				for _, path := range []string{"bytes", "fmt", "io", "log", "os", "reflect", "sync", "sync/atomic", "unsafe", "m/app", "m/h", "m/k", "m/x"} {
					if path != "m/"+name && regexp.MustCompile(`(^|[^.\w])`+filepath.Base(path)+`\.`).MatchString(src) {
						imports += "import \"" + path + "\"\n"
					}
				}
				files[name+"/p.go"] = "package " + name + "\n\n" + imports + "\n" + strings.TrimPrefix(src, "package "+name+"\n") + "\n"
			}
			if app := tc.app; tc.name == "node: in k" {
				add("k", tc.k+app)
			} else {
				add("k", tc.k)
				add("app", app)
			}
			add("h", tc.h)
			add("x", tc.x)
			_, err := Dir(filepath.Join(writeFiles(t, files), "k"), Options{})
			if tc.bad != (err != nil) || err != nil && !regexp.MustCompile(`issue #(1775|1532|1434|1535|723)\)`).MatchString(err.Error()) {
				t.Errorf("error = %v, want an error: %v", err, tc.bad)
			}
		})
	}
}
