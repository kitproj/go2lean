package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The package a of TestImporterRegisters: F has a contract that is wrong if the code of another
// package changes n, or b.
const (
	regState = `package a

import "log"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
`
	regArg = `package a

import "log"

type T struct{ N int }

//lean:may_panic
//lean:requires len(b) == 1
//lean:ensures len(b) == 1 && b[0] == 5
func F(b []byte) { b[0] = 5; log.Print("a") }
`
)

// TestImporterRegisters has packages that import a and register code (issue #1432). want is a part
// of the error, or "" if F is accepted.
func TestImporterRegisters(t *testing.T) {
	for _, tc := range []struct {
		name, a, want string
		files         map[string]string
	}{
		{"a method of main", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a variable of main", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

var c int

type w struct{}

func (w) Write(b []byte) (int, error) { c++; return len(b), nil }
func init()                           { log.SetOutput(w{}) }
func main()                           { println(a.F()) }
`,
		}},
		{"os.Stdout", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
	"os"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { log.SetOutput(os.Stdout) }
func main()                             { println(a.F()) }
`,
		}},
		{"a file", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
	"os"
)

func main() {
	f, err := os.Create("/dev/null")
	if err != nil {
		panic(err)
	}
	log.SetOutput(f)
	println(a.F())
}
`,
		}},
		{"a file and an argument", regArg, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
	"os"
)

func main() {
	f, err := os.Create("/dev/null")
	if err != nil {
		panic(err)
	}
	log.SetOutput(f)
	a.F([]byte{1})
}
`,
		}},
		{"an argument", regArg, "writes memory that other code can have", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{ b []byte }

func (x w) Write(b []byte) (int, error) { x.b[0] = 9; return len(b), nil }
func init()                             {}
func main()                             { b := []byte{1}; log.SetOutput(w{b}); a.F(b); println(b[0]) }
`,
		}},
		{"a buffer", regArg, "writes memory that other code can have", map[string]string{
			"m": `package main

import (
	"bytes"
	"example.com/p/a"
	"log"
)

func main() { var x bytes.Buffer; log.SetOutput(&x); a.F([]byte{1}) }
`,
		}},
		{"a variable that is an argument", regArg, "writes memory that other code can have", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

var g = []byte{1}

type w struct{}

func (w) Write(b []byte) (int, error) { g[0] = 9; return len(b), nil }
func main()                           { log.SetOutput(w{}); a.F(g); println(g[0]) }
`,
		}},
		{"a helper that registers", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

func Set(w io.Writer) { log.SetOutput(w) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { h.Set(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"slog", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log/slog"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                           { slog.SetDefault(slog.New(slog.NewTextHandler(w{}, nil))) }
func main()                           { println(a.F()) }
`,
		}},
		{"a package that main imports", regState, "changes a package-level variable or the heap", map[string]string{
			"b": `package b

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func Init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/b"
)

func main() { b.Init(); println(a.F()) }
`,
		}},
		{"nothing registered", regState, "", map[string]string{
			"m": `package main

import "example.com/p/a"

func main() { println(a.F()) }
`,
		}},
		{"a package of no program with a", regState, "", map[string]string{
			"x": `package x

import "log"

type w struct{ b []byte }

func (x w) Write(b []byte) (int, error) { x.b[0] = 1; return len(b), nil }
func Init(b []byte)                     { log.SetOutput(w{b}) }
`,
			"m": `package main

import "example.com/p/a"

func main() { println(a.F()) }
`,
		}},
		{"a package that does not compile", regState, "go2lean cannot read this package", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

func main() { log.SetOutput(undefined); println(a.F()) }
`,
		}},
		{"a package for another system", regState, "", map[string]string{
			"m": `//go:build windows

package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func main()                           { log.SetOutput(w{}); println(a.F()) }
`,
		}},
		{"the state of a package that a imports", `package a

import "example.com/p/d"

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) { return d.F() }
`, "changes a package-level variable or the heap", map[string]string{
			"d": `package d

import "log"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/d"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { d.Bump(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"the state of a package that a imports, in another program", `package a

import "example.com/p/d"

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) { return d.F() }
`, "", map[string]string{
			"d": `package d

import "log"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
`,
			"m": `package main

import (
	"example.com/p/d"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { d.Bump(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(d.F()) }
`,
		}},
		{"a function value", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{ f func() }

func (x w) Write(b []byte) (int, error) { x.f(); return len(b), nil }
func main()                             { log.SetOutput(w{a.Bump}); println(a.F()) }
`,
		}},
		{"a method of a logger", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { log.Default().SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a writer that reads the state", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { _ = a.Get(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a setter of a", `package a

import (
	"io"
	"log"
)

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
func SetLog(w io.Writer) { log.SetOutput(w) }
`, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { a.SetLog(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a setter of a and os.Stdout", `package a

import (
	"io"
	"log"
)

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
func SetLog(w io.Writer) { log.SetOutput(w) }
`, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"os"
)

func main() { a.SetLog(os.Stdout); println(a.F()) }
`,
		}},
		{"flag.Func", `package a

import "flag"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	flag.Parse()
	return n
}
`, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"flag"
	"os"
)

func main() {
	flag.Func("x", "", func(string) error { a.Bump(); return nil })
	os.Args = []string{"m", "-x", "1"}
	println(a.F())
}
`,
		}},
		{"rand.Reader", `package a

import "crypto/rand"

//lean:may_panic
//lean:ensures len(b) == 4
func F() (b []byte) {
	b = make([]byte, 4)
	if _, err := rand.Read(b); err != nil {
		return make([]byte, 4)
	}
	return b
}
`, "can panic, and the model", map[string]string{
			"m": `package main

import (
	"crypto/rand"
	"example.com/p/a"
)

type r struct{}

func (r) Read(b []byte) (int, error) { panic("x") }
func main()                          { rand.Reader = r{}; a.F() }
`,
		}},
		{"expvar", `package a

import "expvar"

var n int

func Bump() { n++ }

//lean:trusted
//lean:ensures true
func show() { _ = expvar.Get("x").String() }

//lean:ensures r == 0
func F() (r int) { n = 0; show(); return n }
`, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"expvar"
)

func main() { expvar.Publish("x", expvar.Func(func() any { a.Bump(); return 1 })); println(a.F()) }
`,
		}},
		{"a type of a package with no model", regState, "changes a package-level variable or the heap", map[string]string{
			"b": `package b

import "example.com/p/a"

type W struct{}

func (W) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }

//lean:ensures true
func Bad(c chan int) int {
	select {
	case x := <-c:
		return x
	default:
		return 0
	}
}
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/b"
	"log"
)

func main() { log.SetOutput(b.W{}); println(a.F()) }
`,
		}},
		{"a function value that registers", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { f := log.SetOutput; f(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a logger of another package", regState, "changes a package-level variable or the heap", map[string]string{
			"c": `package c

import "log"

var L = log.Default()
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/c"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { c.L.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a logger in an interface", regState, "changes a package-level variable or the heap", map[string]string{
			"c": `package c

import (
	"io"
	"log"
)

type S interface{ SetOutput(io.Writer) }

func L() S { return log.Default() }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/c"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { c.L().SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a type of a third package", regState, "changes a package-level variable or the heap", map[string]string{
			"b": `package b

import "example.com/p/a"

type W struct{}

func (W) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/b"
	"log"
)

func main() { log.SetOutput(b.W{}); println(a.F()) }
`,
		}},
		{"memory that a does not get", regArg, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{ t *a.T }

func (x w) Write(b []byte) (int, error) { x.t.N++; return len(b), nil }
func main()                             { log.SetOutput(w{&a.T{}}); a.F([]byte{1}) }
`,
		}},
		{"an import with a name", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	l "log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func main()                           { l.SetOutput(w{}); println(a.F()) }
`,
		}},
		{"an import with a dot", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	. "log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func main()                           { SetOutput(w{}); println(a.F()) }
`,
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			write := func(name, src string) {
				p := filepath.Join(dir, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			write("go.mod", "module example.com/p\n\ngo 1.24\n")
			write("a/a.go", tc.a)
			write("a/a_test.go", "package a\n\nimport (\n\t\"log\"\n\t\"testing\"\n)\n\ntype w struct{}\n\nfunc (w) Write(b []byte) (int, error) { panic(1) }\n\nfunc TestF(t *testing.T) { log.SetOutput(w{}) }\n")
			for p, src := range tc.files {
				write(p+"/f.go", src)
			}
			for _, s := range []*Session{nil, NewSession()} {
				_, err := Dir(filepath.Join(dir, "a"), Options{Session: s})
				if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
					t.Errorf("error %v, want %q", err, tc.want)
				}
			}
		})
	}
}
