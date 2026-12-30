//go:build ignore

// The stand-in number of the README area "Pointers and shared state" (#1566).
//
//	scripts/needs-survey.sh OUT && go run scripts/pointers-standin.go OUT
//
// It reads the raw output of needs-survey.sh for the pinned modules, and counts
// functions, not places: one function can have many places, and a place that gets
// another error is still an error.
//
//   - in the area: a function with a pointer, a slice or a map in its receiver,
//     parameters or results, or a body with &x, new, make, or such a type;
//   - passes: it is in the area and has no blocker;
//   - stopped: it is in the area, and each of its places is one of the area
//     (areaPlace), so nothing else stops it.
//
// The stand-in is passes / (passes + stopped). A function with a place of another
// area (a library call with no model, an interface, a type of another module, a loop
// with no //lean:decreases) is in neither: it says nothing about pointers. So the stand-in is not the share of functions that translate; the
// script prints passes / in the area too, which work on each area moves.
//
// A function that passes has a model, and not a proof. The modules have no
// //lean:heap, so a list that go2lean accepts with the mark counts as stopped.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/build"
	"go/parser"
	"go/token"
	"log"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

// areaPlace are the errors of the area with no rule of shared memory in the
// output of go2lean needs. An error with a rule is always one of the area. A call of
// a function value that go2lean does not see is one if it can change, or gets, a
// package-level variable: without the shared state there is no error.
var areaPlace = regexp.MustCompile(`package-level variable|^a call of a function that writes an argument|^a type that contains itself|^return f\(\) in a function that writes|^defer of a call that writes`)

type need struct {
	Name      string         `json:"name"`
	Rules     map[string]int `json:"rules"`
	Positions []string       `json:"positions"`
}

type report struct {
	Unsupported []need `json:"unsupported"`
	Models      []need `json:"models"`
	// OtherModules are types of a third-party module, and Other are errors of
	// another kind, almost all a missing //lean:decreases.
	OtherModules []need `json:"otherModules"`
	Other        []struct{ Position string }
	Functions    []struct {
		Dir              string
		Total            int
		BlockedFunctions []struct{ Position string }
	}
}

type counts struct{ total, lifted, area, passes, stopped, mixed, other int }

func main() {
	if len(os.Args) != 2 {
		log.Fatal("usage: go run scripts/pointers-standin.go OUT_DIR (of scripts/needs-survey.sh)")
	}
	script, err := os.ReadFile("scripts/needs-survey.sh")
	if err != nil {
		log.Fatal(err)
	}
	var sum counts
	fmt.Printf("%-34s %6s %6s %7s %8s %7s\n", "module", "funcs", "area", "passes", "stopped", "share")
	for _, m := range regexp.MustCompile(`(?m)^(?:modules=')?([\w./-]+\.[\w./-]+@v[\w.-]+)'?$`).FindAllStringSubmatch(string(script), -1) {
		c := module(os.Args[1], m[1])
		show(strings.SplitN(m[1], "/", 2)[1], c)
		sum = counts{sum.total + c.total, sum.lifted + c.lifted, sum.area + c.area, sum.passes + c.passes, sum.stopped + c.stopped, sum.mixed + c.mixed, sum.other + c.other}
	}
	show("all", sum)
	fmt.Printf("\nstand-in: %d of %d = %.2f%%\n", sum.passes, sum.passes+sum.stopped, share(sum.passes, sum.passes+sum.stopped))
	fmt.Printf("in the area with no blocker: %d of %d = %.2f%%\n", sum.passes, sum.area, share(sum.passes, sum.area))
	fmt.Printf("function literals counted with their function: %d\n", sum.lifted)
	fmt.Printf("stopped by the area and by something else: %d; only by something else: %d\n", sum.mixed, sum.other)
}

func share(a, b int) float64 {
	if b == 0 {
		return 0
	}
	return 100 * float64(a) / float64(b)
}

func show(name string, c counts) {
	fmt.Printf("%-34s %6d %6d %7d %8d %6.1f%%\n", name, c.total, c.area, c.passes, c.stopped, share(c.passes, c.passes+c.stopped))
}

// fn is a function with a body: its lines, and what its places are.
type fn struct {
	from, to                    token.Position
	inArea, blocked, area, rest bool
}

func module(out, mod string) counts {
	name, _, _ := strings.Cut(mod, "@")
	raw, err := os.ReadFile(filepath.Join(out, "raw", strings.ReplaceAll(name, "/", "_")+".json"))
	if err != nil {
		log.Fatal(err)
	}
	var rep report
	if err := json.Unmarshal(raw, &rep); err != nil {
		log.Fatalf("%s: %v", name, err)
	}
	b, err := exec.Command("go", "mod", "download", "-json", mod).Output()
	var dl struct{ Dir string }
	if err != nil || json.Unmarshal(b, &dl) != nil {
		log.Fatalf("%s: go mod download: %v", mod, err)
	}
	var c counts
	files := map[string][]*fn{}
	for _, p := range rep.Functions {
		n := 0
		for file, fns := range functions(dl.Dir, p.Dir) {
			files[file] = fns
			n += len(fns)
		}
		// go2lean needs also counts the function literals that it lifts to
		// functions. Here they are a part of the function around them.
		c.lifted += p.Total - n
		c.total += n
	}
	at := func(pos string, do func(*fn)) {
		s := strings.Split(pos, ":")
		if len(s) < 3 {
			return
		}
		line, _ := strconv.Atoi(s[1])
		col, _ := strconv.Atoi(s[2])
		for _, f := range files[filepath.Clean(s[0])] {
			if (line > f.from.Line || line == f.from.Line && col >= f.from.Column) && (line < f.to.Line || line == f.to.Line && col <= f.to.Column) {
				do(f)
			}
		}
	}
	for _, p := range rep.Functions {
		for _, bf := range p.BlockedFunctions {
			at(bf.Position, func(f *fn) { f.blocked = true })
		}
	}
	for _, u := range rep.Unsupported {
		mine := len(u.Rules) > 0 || areaPlace.MatchString(u.Name)
		for _, pos := range u.Positions {
			at(pos, func(f *fn) { f.area, f.rest = f.area || mine, f.rest || !mine })
		}
	}
	for _, u := range append(rep.Models, rep.OtherModules...) {
		for _, pos := range u.Positions {
			at(pos, func(f *fn) { f.rest = true })
		}
	}
	for _, o := range rep.Other {
		at(o.Position, func(f *fn) { f.rest = true })
	}
	for _, fns := range files {
		for _, f := range fns {
			if !f.inArea {
				continue
			}
			c.area++
			switch {
			case !f.blocked:
				c.passes++
			case f.area && !f.rest:
				c.stopped++
			case f.area:
				c.mixed++
			default:
				c.other++
			}
		}
	}
	return c
}

// functions gives the functions of the package in dir, by file.
func functions(root, dir string) map[string][]*fn {
	ctx := build.Default
	ctx.CgoEnabled = false
	pkg, err := ctx.ImportDir(filepath.Join(root, dir), 0)
	if err != nil {
		log.Fatal(err)
	}
	out := map[string][]*fn{}
	for _, name := range pkg.GoFiles {
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, filepath.Join(root, dir, name), nil, parser.ParseComments)
		if err != nil {
			log.Fatal(err)
		}
		key := filepath.Clean(filepath.Join(dir, name))
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			out[key] = append(out[key], &fn{from: fset.Position(fd.Pos()), to: fset.Position(fd.End()), inArea: inArea(fd)})
		}
	}
	return out
}

// inArea tells if the function has a pointer, a slice or a map, as far as its
// text says.
func inArea(fd *ast.FuncDecl) bool {
	found := false
	ast.Inspect(fd, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.StarExpr, *ast.MapType:
			found = true // also *p in the body
		case *ast.ArrayType:
			found = found || n.Len == nil
		case *ast.UnaryExpr:
			found = found || n.Op == token.AND
		case *ast.CallExpr:
			if id, ok := n.Fun.(*ast.Ident); ok && (id.Name == "new" || id.Name == "make") {
				found = true
			}
		}
		return !found
	})
	return found
}
