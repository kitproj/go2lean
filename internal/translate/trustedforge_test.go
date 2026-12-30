package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTrustedForge has bodies of trusted functions, and tells if each can make a pointer
// from a number (issue #910).
func TestTrustedForge(t *testing.T) {
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{"func T(a int) { *(*byte)(unsafe.Pointer(uintptr(a))) = 7 }", true},
		{"func T(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { u := a + 8; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T() { *(*byte)(unsafe.Pointer(uintptr(keep))) = 7 }", true},
		{"func T(a [1]int) { *(*byte)(unsafe.Pointer(uintptr(a[0]))) = 7 }", true},
		{"func T(p *int) { u := uintptr(unsafe.Pointer(p)); u = uintptr(*p); *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(p *int, a uintptr) { *(*byte)(unsafe.Pointer(a - uintptr(unsafe.Pointer(p)))) = 7 }", true},
		{"func T(p *int) { u := uintptr(unsafe.Pointer(p)); set(&u); *(*byte)(unsafe.Pointer(u)) = 7 }\n\nfunc set(u *uintptr) { *u = 0 }", true},
		{"func T(p *int) { f := func(u uintptr) { *(*byte)(unsafe.Pointer(u)) = 7 }; f(uintptr(*p)) }", true},
		{"func T(p *int) { f := func(u uintptr) { *(*byte)(unsafe.Pointer(u)) = 7; u = uintptr(unsafe.Pointer(p)) }; f(uintptr(*p)) }", true},
		{"func T(a int) { **(**byte)(unsafe.Pointer(&a)) = 7 }", true},
		{"func T(a int) { p := unsafe.Pointer(&a); **(**byte)(p) = 7 }", true},
		{"func T(a []uint64) { (*(*[]byte)(unsafe.Pointer(&a[0])))[0] = 7 }", true},
		{"func T(a []uint64) { (*(*struct{ s []byte })(unsafe.Add(unsafe.Pointer(&a[0]), 8))).s[0] = 7 }", true},
		{"func T(a int) { h := reflect.SliceHeader{Data: uintptr(a), Len: 1, Cap: 1}; (*(*[]byte)(unsafe.Pointer(&h)))[0] = 7 }", true},
		{"func T(a int) int { return int((*(*string)(unsafe.Pointer(&[2]int{a, 1})))[0]) }", true},

		// A function value from other code.
		{"func T(a uintptr) { poke(a) }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { poke(a) }\n\nvar poke func(uintptr)\n\nfunc init() { poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 } }", true},
		{"func T(a uintptr) { poke[0](a) }\n\nvar poke = []func(uintptr){put}\n\nfunc put(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { poke.f(a) }\n\nvar poke = struct{ f func(uintptr) }{put}\n\nfunc put(a uintptr) { put2(a) }\n\nfunc put2(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { get()(a) }\n\nfunc get() func(uintptr) { return poke }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { poke(a) }\n\nvar poke = put[int]\n\nfunc put[T any](a uintptr) { *(*T)(unsafe.Pointer(a)) = *new(T) }", true},
		{"func T(a uintptr) { f := poke; f(a) }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},

		{"func T(a uintptr) { f := func(uintptr) {}; f(a) }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", false},
		{"func T(a int) { read(a) }\n\nvar read = func(a int) {}\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", false},
		{"func T(p *int) { *(*byte)(unsafe.Pointer(uintptr(unsafe.Pointer(p)) + 1)) = 7 }", false},
		{"func T(p *int) { u := uintptr(unsafe.Pointer(p)); u += 1; *(*byte)(unsafe.Pointer(u)) = 7 }", false},
		{"func T(p *int) { n := int(uintptr(unsafe.Pointer(p))); *(*byte)(unsafe.Pointer(uintptr(n))) = 7 }", false},
		{"func T(p *int) { *(*byte)(unsafe.Pointer(1 + uintptr(unsafe.Pointer(p)))) = 7 }", false},
		{"func T(p *int) { *(*byte)(unsafe.Pointer(reflect.ValueOf(p).Pointer())) = 7 }", false},
		{"func T() bool { return unsafe.Pointer(uintptr(0)) == nil }", false},
		{"func T(s []byte) int { return *(*int)(unsafe.Pointer(&s)) }", false},
		{"func T(s []byte) int { return (*[3]int)(unsafe.Pointer(&s))[1] }", false},
		{"func T(s []byte) int { return len(*(*string)(unsafe.Pointer(&s))) }", false},
		{"func T(s []byte) int { p := unsafe.Pointer(&s); return len(*(*string)(p)) }", false},
		{"func T(s []uint32) byte { return *(*byte)(unsafe.Add(unsafe.Pointer(&s[0]), 1)) }", false},
		{"func T(f float64) uint64 { return *(*uint64)(unsafe.Pointer(&f)) }", false},
	} {
		src := "package p\n\nimport (\n\t\"reflect\"\n\t\"unsafe\"\n)\n\nvar _ = reflect.ValueOf\n\nvar _ unsafe.Pointer\n\nvar keep uint64\n\n" +
			"//lean:trusted\n//lean:ensures true\n" + tc.code + "\n\n//lean:ensures true\nfunc Keep() { keep = 1 }\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #910)"); got != tc.bad {
			t.Errorf("%s\n\terror = %v, want an error of issue #910: %v", tc.code, err, tc.bad)
		}
	}
}

// TestTrustedForgeDep has a trusted function that calls a function of another package that
// makes a pointer from a number, by its name, as a variable, and as a method of an interface.
func TestTrustedForgeDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\nimport \"unsafe\"\n\nfunc Poke(a uintptr) { poke(a) }\n\nfunc poke(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }\n",
		"dep/v.go": "package dep\n\nvar Var = poke\n\ntype I interface{ Poke(a uintptr) }\n\ntype impl struct{}\n\nfunc (impl) Poke(a uintptr) { poke(a) }\n\nfunc New() I { return impl{} }\n",
		"q/q.go":   "package q\n\nimport \"m/dep\"\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { dep.Var(uintptr(a)) }\n",
		"r/r.go":   "package r\n\nimport \"m/dep\"\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { dep.New().Poke(uintptr(a)) }\n",
		"p/p.go":   "package p\n\nimport \"m/dep\"\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { dep.Poke(uintptr(a)) }\n",
	})
	for _, p := range []string{"p", "q", "r"} {
		_, err := Dir(filepath.Join(dir, p), Options{})
		if err == nil || !strings.Contains(err.Error(), "(unsafe.Pointer of a number at d.go:7)") {
			t.Errorf("%s: error = %v", p, err)
		}
	}
}
