package translate

import (
	"strings"
	"testing"
)

// TestMadeErrors checks which code makes an error with memory in it, so that a
// trusted function that writes a parameter cannot return an error (issue #912).
func TestMadeErrors(t *testing.T) {
	const my = "type my []int\nfunc (my) Error() string { return \"\" }\n"
	const st = "type E struct{ s []int; n int; e error }\nfunc (*E) Error() string { return \"\" }\n"
	const inner = "type B struct{ s []int }\nfunc (x *B) set(m []int) { x.s = m }\ntype E struct{ B; f B }\nfunc (*E) Error() string { return \"\" }\n"
	for _, tc := range []struct {
		code string
		made bool
	}{
		// No value has memory.
		{my, false},
		{st, false},
		{my + "func f(e error) int { var m my; if errors.As(e, &m) { return m[0] }; return len(m) }", false},
		{my + "func f(e error) int { m, ok := e.(my); if ok { return m[0] }; switch m := e.(type) { case my: return m[0] }; m, _ = e.(my); return 0 }", false},
		{my + "func f(e, g error) int { m, ok := e.(my); m, ok = g.(my); var n, _ = e.(my); var s, _ = any(e).([]int); _ = ok; return len(m) + len(n) + len(s) }", false},
		{my + "func f(e any) int { switch x := e.(type) { case []int: return x[0]; case my: return x[0]; case error, string: _ = x }; return 0 }", false},
		{st + "var Err = &E{n: 1}\nvar _ error = (*E)(nil)\nfunc f(n int) *E { e := &E{n: n, s: nil}; e.n++; p := &e.n; *p = 2; return e }", false},
		{st + "func f(e error) error { x := &E{e: e}; x.e = e; return x }", false},
		{st + "func f(n int) error { return &E{n: n, e: &E{}} }", false},
		{st + "func f(e *E) { e.s[0] = 1; for i := range e.s { e.s[i] = 1 } }", false},
		{st + "func f(e error) string { var x *E; if errors.As(e, &x) { return fmt.Sprint(x) }; return fmt.Sprint(e) }", false},
		{"type E struct{ n int }\nfunc (E) Error() string { return \"\" }\nfunc f(n int) error { return E{n} }", false},
		// These can put memory in one.
		{my + "func f(s []int) error { return my(s) }", true},
		{my + "func f(s []int) error { var e my; e = s; return e }", true},
		{my + "func f(s []int) error { var e my = s; return e }", true},
		{my + "func f(s []int) my { return s }", true},
		{my + "func f(e my) error { return e }", true},
		{my + "func (e my) f(s []int) error { e = s; return e }", true},
		{my + "func g(s []int) ([]int, int) { return s, 1 }\nfunc f(s []int) error { var e my; e, _ = g(s); return e }", true},
		{my + "func f(s any) error { var e my; e, _ = s.([]int); return e }", true},
		{my + "func f(s any) error { var e my; (e), _ = (s.([]int)); return e }", true},
		{my + "func f(s any) error { var e my; ok := false; if e, ok = s.([]int); ok { return e }; return nil }", true},
		{my + "func f(s any) error { var e my; for e, _ = s.([]int); len(e) > 9; {}; return e }", true},
		{my + "func f(s any) error { var e my; e, ok := s.([]int); _ = ok; return e }", true},
		{my + "func f(s any) error { var e my; switch e, _ = s.([]int); len(e) {}; return e }", true},
		{my + "func f(s any) error { var e my; func() { e, _ = s.([]int) }(); return e }", true},
		{my + "func f(s map[int][]int) error { var e my; e, _ = s[1]; return e }", true},
		{my + "func f(s chan []int) error { var e my; e, _ = <-s; return e }", true},
		{my + "func f(s chan []int) error { var e my; select { case e = <-s: }; return e }", true},
		{my + "func f(s chan []int) error { var e my; select { case e, _ = <-s: }; return e }", true},
		{st + "func f(s any) error { var e E; e, _ = s.(struct{ s []int; n int; e error }); return &e }", true},
		{st + "func g(e error) (*E, int) { x, _ := e.(*E); return x, 1 }\nfunc h(x any, n int) { json.Unmarshal(nil, x) }\nfunc f(e error) { h(g(e)) }", true},
		{my + "func f(s [][]int) error { var e my; for _, e = range s {}; return e }", true},
		{my + "func f(s []int) error { c := make(chan my, 1); c <- s; return <-c }", true},
		{my + "type b struct{ m my }", true},
		{my + "type a = my", true},
		{my + "func f(s []int) error { return *(*my)(&s) }", true},
		{my + "func f(s []int) error { var e my; p := (*[]int)(&e); *p = s; return e }", true},
		{my + "func g[T any](a, b T) T { return b }\nfunc f(s []int) error { var e my; return g(e, s) }", true},
		{my + "func g[T ~[]int](e T, s []int) T { return T(s) }\nfunc f(s []int) error { var e my; return g(e, s) }", true},
		{my + "func f(s []int) error { var e my; e = append(e, 1); return e }", true},
		{my + "func f(e error) bool { _, ok := e.(my); return ok || reflect.DeepEqual(e, nil) }", true},
		{my + "func f(e error) uintptr { _, _ = e.(my); return unsafe.Sizeof(e) }", true},
		{my + "func f(e error, b []byte) { if m, ok := e.(my); ok { json.Unmarshal(b, m) } }", true},
		{my + "func f(e error, b []byte) { json.Unmarshal(b, e) }", true},
		{st + "func f(s []int) error { return &E{s: s} }", true},
		{st + "func f(s []int) error { return &E{s, 1, nil} }", true},
		{st + "func f(s []int) error { e := &E{}; e.s = s; return e }", true},
		{st + "func f(s []int) error { e := &E{}; e.n, e.s = 1, s; return e }", true},
		{st + "func f(s [][]int) error { e := &E{}; for _, e.s = range s {}; return e }", true},
		{st + "func f(s []int) error { e := &E{}; p := &e.s; *p = s; return e }", true},
		{st + "func g(p *[]int, s []int) { *p = s }\nfunc f(s []int) error { e := &E{}; g(&e.s, s); return e }", true},
		{st + "func f(e *E, x struct{ s []int; n int; e error }) { *e = x }", true},
		{st + "func f(x struct{ s []int; n int; e error }) error { e := E{}; e = x; return &e }", true},
		{st + "func f(e *E, s []int) { x := (*struct{ s []int; n int; e error })(e); x.s = s }", true},
		{inner + "func f(s []int) error { e := &E{}; e.f.set(s); return e }", true},
		{inner + "func f(s []int) error { e := &E{}; e.set(s); return e }", true},
		{inner + "func f(s []int) error { e := &E{}; g := e.B.set; g(s); return e }", true},
		{"type E[T any] struct{ s T }\nfunc (E[T]) Error() string { return \"\" }\nfunc f(s []int) error { return E[[]int]{s} }", true},
		{"type E struct{ x any }\nfunc (E) Error() string { return \"\" }\nfunc f(s []int) error { return E{s} }", true},
		{"type E struct{ w io.Writer }\nfunc (E) Error() string { return \"\" }\nfunc f(w io.Writer) error { return E{w} }", true},
		{"type E func() int\nfunc (E) Error() string { return \"\" }\nfunc f(s []int) error { return E(func() int { return s[0] }) }", true},
		{"func f(s []int) error { type l struct{ error; s []int }; return l{nil, s} }", true},
	} {
		src := "package p\n\n"
		for _, p := range []string{"encoding/json", "errors", "fmt", "io", "reflect", "unsafe"} {
			if strings.Contains(tc.code, p[strings.LastIndex(p, "/")+1:]+".") {
				src += "import \"" + p + "\"\n"
			}
		}
		src += "\n" + tc.code + "\n"
		tr, err := check(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err != nil {
			t.Errorf("%s: %v", tc.code, err)
			continue
		}
		if made := tr.errorsMade(); made != tc.made {
			t.Errorf("%s: errorsMade = %v, want %v", tc.code, made, tc.made)
		}
	}
}
