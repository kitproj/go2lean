package translate

import (
	"strings"
	"testing"
)

// The package of TestErrSlice: an error type with a field that points to a slice.
const errSliceHeader = `package p

import (
	"errors"
	"fmt"
	"runtime"
)

var _ = fmt.Sprint
var _ = errors.New

type stack []uintptr

type withStack struct {
	msg string
	s   *stack
}

func (w *withStack) Error() string { return w.msg }

func callers() *stack {
	var pcs [32]uintptr
	n := runtime.Callers(3, pcs[:])
	var st stack = pcs[0:n]
	return &st
}

//lean:ensures true
func Mk() error { return &withStack{"a", callers()} }
`

// Code of the package that can write the slice of an error, also code with no
// proof, makes the error type unsupported (issue #1630).
func TestErrSlice(t *testing.T) {
	for name, src := range map[string]string{
		"read": `func (s *stack) Len() int { n := 0; for _, x := range *s { if x > 0 { n++ } }; return n + len(*s) + int((*s)[0]) }
func (w *withStack) L() int { if w.s == nil { return 0 }; t := w.s; return t.Len() }`,
		"as": `//lean:ensures true
func As(err error) int { var w *withStack; if errors.As(err, &w) { return len(w.msg) }; return 0 }`,
		"plain": ``,
		"make": `//lean:ensures true
func mk2() *stack { st := make(stack, 2); st[0] = 1; return &st }`,
	} {
		t.Run("good "+name, func(t *testing.T) {
			res, err := Sources(map[string][]byte{"p.go": []byte(errSliceHeader + src)}, Options{})
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(res.Gen, ".words x.s") {
				t.Fatal(res.Gen)
			}
		})
	}
	for name, src := range map[string]string{
		"write-elem": `func (s *stack) Z() { (*s)[0] = 1 }`,
		"write-inc":  `func (s *stack) Z() { (*s)[0]++ }`,
		"write-star": `func (s *stack) Z() { *s = nil }`,
		"addr":       `func (s *stack) Z() *uintptr { return &(*s)[0] }`,
		"slice":      `func (s *stack) Z() []uintptr { return (*s)[1:] }`,
		"leak":       `func (s *stack) Z() []uintptr { return *s }`,
		"conv":       `func (s *stack) Z() *[]uintptr { return (*[]uintptr)(s) }`,
		"any":        `func (s *stack) Z() any { return s }`,
		"anyret": `func g() (*stack, error) { return callers(), nil }
func Z() any { var x any; x, _ = g(); return x }`,
		"print": `func (s *stack) Z() { fmt.Println(s) }`,
		"alias": `type other = stack
func Z(p *other) { (*p)[0] = 1 }`,
		"deftype": `type other stack`,
		"param":   `func z(p *stack) { _ = p }`,
		"global": `var keep = callers()
func Z() { _ = keep }`,
		"global2":  `var keep *stack`,
		"fnval":    `var F = callers`,
		"exported": `func Get(w *withStack) *stack { return w.s }`,
		"mval": `func (s *stack) L() int { return len(*s) }
func Z(w *withStack) func() int { return w.s.L }`,
		"mexpr": `func (s *stack) L() int { return len(*s) }
var G = (*stack).L`,
		"append":   `func (s *stack) Z() []uintptr { return append(*s, 1) }`,
		"copy":     `func (s *stack) Z() { copy(*s, []uintptr{1}) }`,
		"clear":    `func (s *stack) Z() { clear(*s) }`,
		"range":    `func (s *stack) Z() { for _, (*s)[0] = range []uintptr{1} { } }`,
		"rangekey": `func (s *stack) Z(x [3]int) { for (*s)[0] = range uintptr(3) { } }`,
		"swap":     `func (s *stack) Z() { (*s)[0], (*s)[1] = (*s)[1], (*s)[0] }`,
		"unproved": `var buf [4]uintptr
func evil() *stack { var st stack = buf[:]; return &st }`,
		"generic": `func id[T any](x T) T { return x }
func Z(w *withStack) { _ = id(w.s) }`,
		"chan": `func Z(w *withStack) { c := make(chan *stack, 1); c <- w.s }`,
		"cmp":  `func Z(w *withStack) bool { return w.s == callers() }`,
		"iface": `type I interface{ G() *stack }
func (w *withStack) G() *stack { return w.s }`,
		"closure":  `func Z(w *withStack) func() { return func() { p := w.s; (*p)[0] = 2 } }`,
		"ptrptr":   `func Z(w *withStack) { p := &w.s; (**p)[0] = 2 }`,
		"arr":      `func Z(w *withStack) { a := [...]*stack{w.s}; _ = a }`,
		"arrinfer": `func Z(w *withStack) { s := struct{ q *stack }{w.s}; (*s.q)[1] = 2 }`,
		"valrecv":  `func (s stack) Z() { s[0] = 1 }`,
		"swtype":   `func Z(x any) { switch y := x.(type) { case *stack: (*y)[0] = 1 } }`,
		"assert":   `func Z(x any) { y, _ := x.(*stack); (*y)[0] = 1 }`,
		"new":      `func z() *stack { p := new(stack); return p }`,
		"dfr": `//lean:ensures true
func mk2() *stack { st := make(stack, 2); defer func() { st[0] = 1 }(); return &st }`,
		"two": `//lean:ensures true
func mk2() *withStack { st := make(stack, 2); w := &withStack{"", &st}; st[0] = 1; return w }`,
	} {
		t.Run("bad "+name, func(t *testing.T) {
			res, err := Sources(map[string][]byte{"p.go": []byte(errSliceHeader + src)}, Options{})
			if err == nil {
				t.Fatal(res.Gen)
			}
			if want := "cannot show that nothing writes it"; !strings.Contains(err.Error(), want) {
				t.Fatalf("want %q, got %v", want, err)
			}
		})
	}
}

// A field or a type that another package can name.
func TestErrSliceExported(t *testing.T) {
	for name, edit := range map[string][2]string{
		"field": {"s   *stack", "S   *stack"},
		"type":  {"stack", "Stack"},
	} {
		t.Run(name, func(t *testing.T) {
			src := strings.ReplaceAll(errSliceHeader, edit[0], edit[1])
			res, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
			if err == nil {
				t.Fatal(res.Gen)
			}
			if !strings.Contains(err.Error(), "is exported") {
				t.Fatal(err)
			}
		})
	}
}

// st := a[:k] moves the array a to st only if nothing names a after it, and no
// other view of a exists.
func TestArrayPartMove(t *testing.T) {
	const header = `package p

func fill(b []int) int { b[0] = 3; return 2 }

//lean:requires 0 <= k && k <= 8
func F(k int) int {
	var a [8]int
	`
	for name, body := range map[string]string{
		"grow":    `st := a[:1]; st = append(st, 7); return st[1]`,
		"reslice": `st := a[:1]; st = st[:k]; return st[0]`,
		"low":     `st := a[1:k]; st[0] = 5; return st[0]`,
		"var":     `var st []int = a[0:k]; return len(st)`,
		"filled":  `_ = fill(a[:]); st := a[:k]; return len(st)`,
	} {
		t.Run("good "+name, func(t *testing.T) {
			if _, err := Sources(map[string][]byte{"p.go": []byte(header + body + "\n}\n")}, Options{}); err != nil {
				t.Fatal(err)
			}
		})
	}
	for name, body := range map[string]string{
		"use-after":  `st := a[:k]; a[0] = 5; return st[0]`,
		"read-after": `st := a[:k]; st[0] = 5; return a[0]`,
		"loop": `n := 0
	//lean:decreases 3 - i
	for i := 0; i < 3; i++ { st := a[:k]; st[0]++; n += st[0] }; return n`,
		"view-before": `x := a[:]; st := a[:k]; st[0] = 5; return x[0]`,
		"ptr-before":  `p := &a; st := a[:k]; st[0] = 5; return p[0]`,
		"bound-name":  `st := a[:len(a)-1]; st[0] = 5; return st[0]`,
		"bound-call":  `st := a[:fill(a[:])]; return st[0]`,
		"full3":       `st := a[:k:k]; st[0] = 1; return st[0]`,
		"assign":      `var st []int; st = a[:k]; st[0] = 1; return st[0]`,
		"two":         `x, y := a[:k], a[k:]; x[0] = 1; return y[0]`,
		"closure":     `g := func() int { return a[0] }; st := a[:k]; st[0] = 5; return g()`,
		"deferred":    `defer func() { _ = a[0] }(); st := a[:k]; st[0] = 5; return 1`,
	} {
		t.Run("bad "+name, func(t *testing.T) {
			res, err := Sources(map[string][]byte{"p.go": []byte(header + body + "\n}\n")}, Options{})
			if err == nil {
				t.Fatal(res.Gen)
			}
			if want := "a slice expression in a function that writes a slice"; !strings.Contains(err.Error(), want) {
				t.Fatalf("want %q, got %v", want, err)
			}
		})
	}
}
