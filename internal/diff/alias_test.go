package diff

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The differential test of aliasing (issue #104). It makes small Go
// functions that copy a slice, a map, a pointer or a struct with a slice in
// it from a source into a destination, write through one of the two names
// and read through one of them. Its caller then reads all the memory of the
// arguments (digest), so that a write that the function does not read is
// seen too. Each function that go2lean accepts must give the same results
// in Go and in the Lean model: the model has no shared memory, so an
// accepted function where the two names share memory and a read sees the
// write is a hole in the checks of shared memory.
//
// The grid is enumerated, not random: each kind × source × destination ×
// write × read. A source or a destination that does not exist for a kind
// (*p for a map) is not in the grid.

// aliasKind is a type whose copies share memory.
type aliasKind struct {
	name  string // the field of T and of Box with this type
	typ   string
	val   string              // a new value
	write func(string) string // a write to the memory past the value
	read  func(string) string // a read of the same memory
	isNil func(string) string // a test that reads only the value
}

var aliasKinds = []aliasKind{
	{"sl", "[]int", "[]int{1, 2}",
		func(x string) string { return x + "[0] = 7" }, func(x string) string { return x + "[0]" }, isEmpty},
	{"mp", "map[int]int", "map[int]int{0: 1}",
		func(x string) string { return x + "[0] = 7" }, func(x string) string { return x + "[0]" }, isNil},
	{"pt", "*N", "&N{x: 1}",
		func(x string) string { return x + ".x = 7" }, func(x string) string { return x + ".x" }, isNil},
	{"st", "S", "S{items: []int{1, 2}}",
		func(x string) string { return x + ".items[0] = 7" }, func(x string) string { return x + ".items[0]" },
		func(x string) string { return isEmpty(x + ".items") }},
}

func isNil(x string) string { return x + " == nil" }

// isEmpty: go2lean has no comparison of a slice with nil.
func isEmpty(x string) string { return "len(" + x + ") == 0" }

// aliasSource is where the value comes from: the expression that gives it,
// the place that names the memory after the copy, and the statements before.
type aliasSource struct {
	name string
	// make gives the parameters of the function (after t, u *T), the
	// statements before the copy, the value, and the place of the source;
	// ok is false if the kind has no such source.
	make func(k aliasKind) (params, pre, val, place string, ok bool)
	loop bool // the copy is in the body of a range over t.<k>s
}

var aliasSources = []aliasSource{
	{name: "param", make: func(k aliasKind) (string, string, string, string, bool) {
		return ", a " + k.typ, "", "a", "a", true
	}},
	{name: "field", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "t." + k.name, "t." + k.name, true
	}},
	{name: "elem", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "t." + k.name + "s[0]", "t." + k.name + "s[0]", true
	}},
	{name: "deref", make: func(k aliasKind) (string, string, string, string, bool) {
		if k.name != "st" {
			return "", "", "", "", false
		}
		return "", "", "*t.pst", "t.pst", true
	}},
	{name: "range", loop: true, make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "v", "t." + k.name + "s[0]", true
	}},
	{name: "call", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "get(t)", "t." + k.name, true
	}},
	{name: "new", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "\tv := " + k.val + "\n", "v", "v", true
	}},
}

// aliasDest is where the value goes: the statement before the copy, the
// copy of the value e, and the place that names the copy.
type aliasDest struct {
	name string
	make func(k aliasKind, e string, loop bool) (decl, store, place string)
}

var aliasDests = []aliasDest{
	{"local", func(k aliasKind, e string, loop bool) (string, string, string) {
		if loop {
			return "\tvar d " + k.typ + "\n", "d = " + e, "d"
		}
		return "", "d := " + e, "d"
	}},
	{"field", func(k aliasKind, e string, loop bool) (string, string, string) {
		return "", "u." + k.name + " = " + e, "u." + k.name
	}},
	{"elem", func(k aliasKind, e string, loop bool) (string, string, string) {
		return "", "u." + k.name + "s[0] = " + e, "u." + k.name + "s[0]"
	}},
	{"append", func(k aliasKind, e string, loop bool) (string, string, string) {
		return "\tvar l []" + k.typ + "\n", "l = append(l, " + e + ")", "l[0]"
	}},
	{"lit", func(k aliasKind, e string, loop bool) (string, string, string) {
		return "\tvar w Box\n", "w = Box{" + k.name + ": " + e + "}", "w." + k.name
	}},
	{"storedlit", func(k aliasKind, e string, loop bool) (string, string, string) {
		return "", "u.bx = Box{" + k.name + ": " + e + "}", "u.bx." + k.name
	}},
	{"mapval", func(k aliasKind, e string, loop bool) (string, string, string) {
		return "\tmm := map[int]" + k.typ + "{}\n", "mm[0] = " + e, "mm[0]"
	}},
}

const aliasTypes = `package aliasgen

type N struct{ x int }

type S struct{ items []int }

type Box struct {
	sl []int
	mp map[int]int
	pt *N
	st S
}

type T struct {
	sl  []int
	mp  map[int]int
	pt  *N
	st  S
	sls [][]int
	mps []map[int]int
	pts []*N
	sts []S
	pst *S
	bx  Box
}

// digest gives the values that the elements of t start with, one digit
// each (9 for none), so that the test sees each write that the caller of a
// case can see.
func digest(t *T) int {
	n := 0
	n = n*10 + dg(len(t.sl) > 0, at(t.sl))
	n = n*10 + dg(len(t.mp) > 0, t.mp[0])
	n = n*10 + dg(t.pt != nil, ptx(t.pt))
	n = n*10 + dg(len(t.st.items) > 0, at(t.st.items))
	n = n*10 + dg(len(t.sls) > 0 && len(t.sls[0]) > 0, at0(t.sls))
	n = n*10 + dg(len(t.mps) > 0 && len(t.mps[0]) > 0, mp0(t.mps))
	n = n*10 + dg(len(t.pts) > 0 && t.pts[0] != nil, pt0(t.pts))
	n = n*10 + dg(len(t.sts) > 0 && len(t.sts[0].items) > 0, st0(t.sts))
	n = n*10 + dg(t.pst != nil && len(t.pst.items) > 0, pst(t.pst))
	n = n*10 + dg(len(t.bx.sl) > 0, at(t.bx.sl))
	n = n*10 + dg(len(t.bx.mp) > 0, t.bx.mp[0])
	n = n*10 + dg(t.bx.pt != nil, ptx(t.bx.pt))
	n = n*10 + dg(len(t.bx.st.items) > 0, at(t.bx.st.items))
	return n
}

func dg(ok bool, x int) int {
	if !ok {
		return 9
	}
	return x
}

func at(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return s[0]
}

func ptx(p *N) int {
	if p == nil {
		return 0
	}
	return p.x
}

func at0(s [][]int) int {
	if len(s) == 0 {
		return 0
	}
	return at(s[0])
}

func mp0(s []map[int]int) int {
	if len(s) == 0 {
		return 0
	}
	return s[0][0]
}

func pt0(s []*N) int {
	if len(s) == 0 {
		return 0
	}
	return ptx(s[0])
}

func st0(s []S) int {
	if len(s) == 0 {
		return 0
	}
	return at(s[0].items)
}

func pst(p *S) int {
	if p == nil {
		return 0
	}
	return at(p.items)
}

func newT() *T {
	return &T{sl: []int{1, 2}, mp: map[int]int{0: 1}, pt: &N{x: 1}, st: S{items: []int{1, 2}},
		sls: [][]int{{1, 2}}, mps: []map[int]int{{0: 1}}, pts: []*N{&N{x: 1}}, sts: []S{{items: []int{1, 2}}},
		pst: &S{items: []int{1, 2}}}
}

`

// aliasCase is one function of the grid: case_<name> does the copy, the
// write and the read, and Case_<name> calls it on new values.
type aliasCase struct {
	name string
	src  string
}

func aliasCases() []aliasCase {
	var out []aliasCase
	for _, k := range aliasKinds {
		for _, s := range aliasSources {
			params, pre, val, srcPlace, ok := s.make(k)
			if !ok {
				continue
			}
			for _, d := range aliasDests {
				for _, w := range []string{"src", "dst"} {
					for _, r := range []string{"src", "dst"} {
						name := strings.Join([]string{k.name, s.name, d.name, w, r}, "_")
						var b strings.Builder
						fmt.Fprintf(&b, "package aliasgen\n\n")
						e := val
						if s.name == "call" {
							// The getter is in the file of the case: for a
							// pointer, go2lean rejects it.
							fmt.Fprintf(&b, "func get_%s(t *T) %s { return t.%s }\n\n", name, k.typ, k.name)
							e = "get_" + name + "(t)"
						}
						decl, store, dstPlace := d.make(k, e, s.loop)
						place := map[string]string{"src": srcPlace, "dst": dstPlace}
						fmt.Fprintf(&b, "func case_%s(t, u *T%s) int {\n", name, params)
						b.WriteString(pre)
						b.WriteString(decl)
						if s.loop {
							fmt.Fprintf(&b, "\tfor _, v := range t.%ss {\n\t\t%s\n\t}\n", k.name, store)
						} else {
							fmt.Fprintf(&b, "\t%s\n", store)
						}
						if d.name == "local" || d.name == "lit" {
							// A use of the copy that reads no shared memory, so
							// that it is used when neither the write nor the
							// read is through it.
							fmt.Fprintf(&b, "\tif %s {\n\t\treturn -1\n\t}\n", k.isNil(dstPlace))
						}
						fmt.Fprintf(&b, "\t%s\n\treturn %s\n}\n\n", k.write(place[w]), k.read(place[r]))
						fmt.Fprintf(&b, "func Case_%s() (int, int, int) {\n\tt := newT()\n\tu := newT()\n", name)
						args := "t, u"
						if params != "" {
							fmt.Fprintf(&b, "\ta := %s\n", k.val)
							args += ", a"
						}
						fmt.Fprintf(&b, "\tr := case_%s(%s)\n\treturn r, digest(t), digest(u)\n}\n", name, args)
						out = append(out, aliasCase{name, b.String()})
					}
				}
			}
		}
	}
	return out
}

// aliasExcluded are the cases that the test does not run, with the reason
// for each. Each one is a known hole with an issue of its own.
var aliasExcluded = map[string]string{}

func writeAliasPkg(t *testing.T, dir string, cases []aliasCase) {
	t.Helper()
	files := map[string]string{
		"go.mod":   "module aliasgen\n\ngo 1.24\n",
		"types.go": aliasTypes,
	}
	for _, c := range cases {
		files["case_"+c.name+".go"] = c.src
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// TestAliasing is the differential test of aliasing (issue #104).
func TestAliasing(t *testing.T) {
	lean := needLean(t)
	cases := aliasCases()
	all := t.TempDir()
	writeAliasPkg(t, all, cases)
	// The cases that go2lean rejects: an error in the file of a case.
	rejected := map[string]bool{}
	_, err := translate.Dir(all, translate.Options{Root: "Diff"})
	var joined interface{ Unwrap() []error }
	if err != nil && !errors.As(err, &joined) {
		t.Fatal(err)
	}
	if joined != nil {
		for _, e := range joined.Unwrap() {
			var te *translate.Error
			if !errors.As(e, &te) {
				t.Fatal(e)
			}
			base := filepath.Base(te.Pos.Filename)
			name, ok := strings.CutPrefix(strings.TrimSuffix(base, ".go"), "case_")
			if !ok {
				t.Fatalf("an error outside the cases: %v", te)
			}
			rejected[name] = true
		}
	}
	var run []aliasCase
	for _, c := range cases {
		if !rejected[c.name] && aliasExcluded[c.name] == "" {
			run = append(run, c)
		}
	}
	t.Logf("%d cases: %d rejected, %d excluded, %d run", len(cases), len(rejected), len(aliasExcluded), len(run))
	if os.Getenv("GO2LEAN_ALIAS_LIST") != "" {
		var acc []string
		for _, c := range run {
			acc = append(acc, c.name)
		}
		sort.Strings(acc)
		t.Logf("accepted:\n%s", strings.Join(acc, "\n"))
	}
	// Each kind has cases that go2lean accepts: the test is not empty.
	for _, k := range aliasKinds {
		n := 0
		for _, c := range run {
			if strings.HasPrefix(c.name, k.name+"_") {
				n++
			}
		}
		if n == 0 {
			t.Errorf("no case of %s is accepted", k.name)
		}
	}
	if len(run) == 0 {
		return
	}
	dir := t.TempDir()
	writeAliasPkg(t, dir, run)
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 1, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	// The helpers of types.go with int parameters are called too.
	if rep.Calls < len(run) {
		t.Errorf("%d calls, want %d or more", rep.Calls, len(run))
	}
	for _, m := range rep.Mismatches {
		name := strings.TrimSuffix(strings.TrimPrefix(m.Call, "Case_"), "()")
		for _, c := range run {
			if c.name == name {
				t.Errorf("%s: Go %s, Lean %s\n%s", m.Call, m.Go, m.Lean, c.src)
			}
		}
	}
}
