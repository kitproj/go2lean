package diff

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// Calls in the cases of a switch and in the expression of a range loop
// (issue #68).
//
// A switch: Go checks the cases from the top and stops at the first that
// matches, and in a case with a list it checks the expressions from the
// left and stops at the first that matches. So a later call, or an index
// that is out of range, does not run. Each case of the grid has a call or
// an index that panics in a case that Go does not reach for some inputs,
// and reaches for others.
//
// A range loop over a call: Go calls the function one time, before the
// loop, and then reads the elements from the memory of the result at each
// pass. The model reads them from the value of the result. The result is
// a field of the receiver, a parameter, a local copy of a field, a new
// slice with the same elements, or new memory (and, to compare, the range
// is over the field itself); the body writes nothing, the field, the
// parameter, the element through the value or through a copy of it, or the
// field through a call. Each case that go2lean accepts must give the same
// results in Go and in Lean.

// rcTypes are the helpers of the cases.
const rcTypes = `
func (t *T) Sl() []int { return t.sl }

func (t *T) Pts() []*N { return t.pts }

func (t *T) Mp() map[int]int { return t.mp }

func same(a []int) []int { return a }

func clone(a []int) []int {
	var b []int
	b = append(b, a...)
	return b
}

func cloneP(a []*N) []*N {
	var b []*N
	b = append(b, a...)
	return b
}

func fresh() []int { return []int{1, 2} }

func freshP() []*N { return []*N{&N{x: 1}, &N{x: 2}} }

func set1(s []int, v int) {
	s[1] = v
}

func pos(x int) bool { return x > 0 }

func get(a []int, i int) int { return a[i] }
`

// rcKind is the element type of the range loop.
type rcKind struct {
	name  string
	param string // the type of the parameter a
	arg   string // the value of a in the caller
	dig   string // the digest of a
	read  string // the value of the element v that the loop adds
}

var rcKinds = []rcKind{
	{name: "int", param: "[]int", arg: "mk()", dig: "at(a) + 10*at1(a)", read: "v"},
	{name: "ptr", param: "[]*N", arg: "mkP()", dig: "pt0(a) + 10*pt1(a)", read: "v.x"},
	{name: "map", param: "map[int]int", arg: "map[int]int{0: 1}", dig: "a[0]", read: "v"},
}

// rcSource is the range expression; ok is false if the kind has none.
type rcSource struct {
	name string
	make func(k rcKind) (pre, expr string, ok bool)
}

var rcSources = []rcSource{
	// Not a call: the field itself, as before issue #68.
	{"var", func(k rcKind) (string, string, bool) {
		return "", map[string]string{"int": "t.sl", "ptr": "t.pts", "map": "t.mp"}[k.name], true
	}},
	{"method", func(k rcKind) (string, string, bool) {
		return "", map[string]string{"int": "t.Sl()", "ptr": "t.Pts()", "map": "t.Mp()"}[k.name], true
	}},
	{"param", func(k rcKind) (string, string, bool) {
		return "", "same(a)", k.name == "int"
	}},
	{"local", func(k rcKind) (string, string, bool) {
		return "\tb := t.sl\n", "same(b)", k.name == "int"
	}},
	{"clone", func(k rcKind) (string, string, bool) {
		return "", map[string]string{"int": "clone(t.sl)", "ptr": "cloneP(t.pts)"}[k.name], k.name != "map"
	}},
	{"fresh", func(k rcKind) (string, string, bool) {
		return "", map[string]string{"int": "fresh()", "ptr": "freshP()"}[k.name], k.name != "map"
	}},
}

// rcWrites are the writes in the body, in the first pass, so that a later
// pass of Go can see them. copy and store give the value of the loop
// another name, and write through it.
var rcWrites = []struct {
	name  string
	write func(k rcKind) (string, bool)
}{
	{"none", func(k rcKind) (string, bool) { return "", true }},
	{"field", func(k rcKind) (string, bool) {
		return map[string]string{"int": "t.sl[1] = 7", "ptr": "t.pts[1].x = 7", "map": "t.mp[0] = 7"}[k.name], true
	}},
	{"param", func(k rcKind) (string, bool) {
		return map[string]string{"int": "a[1] = 7", "ptr": "a[1].x = 7", "map": "a[0] = 7"}[k.name], true
	}},
	{"value", func(k rcKind) (string, bool) { return "v.x = 7", k.name == "ptr" }},
	{"copy", func(k rcKind) (string, bool) { return "q := v\n\t\t\tq.x = 7", k.name == "ptr" }},
	{"store", func(k rcKind) (string, bool) { return "t.pt = v\n\t\t\tt.pt.x = 8", k.name == "ptr" }},
	{"call", func(k rcKind) (string, bool) {
		return map[string]string{"int": "set1(t.sl, 7)", "ptr": "setN(t.pts[1], 7)"}[k.name], k.name != "map"
	}},
}

// rcExcluded are the cases that the test does not run, with the reason for
// each. They are holes of a range loop over a variable or a field, from
// before issue #68: a range over a call does not have them.
var rcExcluded = map[string]string{
	"rc_int_var_call":  "a call in the body that writes the elements of the field of the range loop: the model reads them from the value of the field before the loop",
	"rc_ptr_var_call":  "the same, through the pointers that the elements are",
	"rc_ptr_var_value": "a write through the value of a range loop over a field of pointers: in Go the node of the field changes, and in the model only the copy",
	"rc_ptr_var_copy":  "the same, through a copy of the value",
}

func rangeCallCases() []aliasCase {
	var out []aliasCase
	for _, k := range rcKinds {
		for _, s := range rcSources {
			pre, expr, ok := s.make(k)
			if !ok {
				continue
			}
			for _, w := range rcWrites {
				write, ok := w.write(k)
				if !ok {
					continue
				}
				name := strings.Join([]string{"rc", k.name, s.name, w.name}, "_")
				var b strings.Builder
				fmt.Fprintf(&b, "package aliasgen\n\n")
				fmt.Fprintf(&b, "func case_%s(t *T, a %s) int {\n%s\tn := 0\n", name, k.param, pre)
				fmt.Fprintf(&b, "\tfor _, v := range %s {\n", expr)
				if write != "" {
					fmt.Fprintf(&b, "\t\tif n == 0 {\n\t\t\t%s\n\t\t}\n", write)
				}
				fmt.Fprintf(&b, "\t\tn = 10*n + %s\n\t}\n\treturn n\n}\n\n", k.read)
				fmt.Fprintf(&b, "func Case_%s() (int, int, int) {\n\tt := newT()\n\ta := %s\n", name, k.arg)
				fmt.Fprintf(&b, "\tr := case_%s(t, a)\n\treturn r, digest(t), %s\n}\n", name, k.dig)
				out = append(out, aliasCase{name, b.String()})
			}
		}
	}
	return out
}

// switchCases: the switches of the grid, each with inputs where Go stops
// before the call or the index that panics, and inputs where it reaches
// it. The parameters are x int and a []int.
var switchCases = []struct {
	name string
	body string
	args []string
}{
	// A call in the second case: get(a, -x) panics for x = 0.
	{"notag", `switch {
	case pos(x):
		return 1
	case get(a, -x) > 0:
		return 2
	default:
		return 3
	}`, []string{"1, []int{5}", "0, []int{5}", "-1, []int{5}", "-1, []int{5, 0}"}},
	// Two calls in one case: get(a, 3) panics if get(a, 0) is not x.
	{"list", `switch x {
	case get(a, 0), get(a, 3):
		return 1
	case get(a, 1):
		return 2
	}
	return 3`, []string{"1, []int{1, 2}", "2, []int{1, 2}", "4, []int{1, 2, 3, 4}", "5, []int{1, 2, 3, 4}"}},
	// Indexes in a list: a[3] panics if a[0] is not x.
	{"index", `switch x {
	case a[0], a[3]:
		return 1
	}
	return 2`, []string{"1, []int{1, 2}", "2, []int{1, 2}", "4, []int{1, 2, 3, 4}"}},
	// Three expressions, the last with a call that panics.
	{"three", `n := 0
	switch {
	case x == 1, pos(x - 1), get(a, x) > 0:
		n = 1
	case len(a) > 1:
		n = 2
	}
	return n`, []string{"1, nil", "3, nil", "0, []int{1}", "-1, []int{1, 2}", "-2, nil"}},
	// A call in the tag, and a later case with a call.
	{"tag", `switch get(a, 0) {
	case x:
		return 1
	case get(a, 1):
		return 2
	}
	return 3`, []string{"1, []int{1}", "2, []int{1}", "2, []int{1, 2}", "0, nil"}},
}

func switchCallCases() []aliasCase {
	var out []aliasCase
	for _, s := range switchCases {
		for i, args := range s.args {
			name := fmt.Sprintf("sw_%s_%d", s.name, i)
			var b strings.Builder
			fmt.Fprintf(&b, "package aliasgen\n\n")
			fmt.Fprintf(&b, "func case_%s(x int, a []int) int {\n\t%s\n}\n\n", name, s.body)
			fmt.Fprintf(&b, "func Case_%s() int {\n\treturn case_%s(%s)\n}\n", name, name, args)
			out = append(out, aliasCase{name, b.String()})
		}
	}
	return out
}

// TestCallsInCasesAndRanges is the differential test of issue #68.
func TestCallsInCasesAndRanges(t *testing.T) {
	lean := needLean(t)
	cases := append(switchCallCases(), rangeCallCases()...)
	all := t.TempDir()
	writeAliasPkg(t, all, cases)
	rejected := map[string]string{}
	_, err := translate.Dir(all, translate.Options{})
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
			if rejected[name] == "" {
				rejected[name] = strings.SplitN(te.Msg, "\n", 2)[0]
			}
		}
	}
	var run []aliasCase
	for _, c := range cases {
		switch {
		case rejected[c.name] != "" && strings.HasPrefix(c.name, "sw_"):
			t.Errorf("%s is rejected: %s", c.name, rejected[c.name])
		case rejected[c.name] != "":
			t.Logf("rejected %s: %s", c.name, rejected[c.name])
		case rcExcluded[c.name] != "":
			t.Logf("excluded %s: %s", c.name, rcExcluded[c.name])
		default:
			run = append(run, c)
		}
	}
	// Each source of a range loop has cases that go2lean accepts.
	for _, s := range rcSources {
		n := 0
		for _, c := range run {
			if parts := strings.Split(c.name, "_"); parts[0] == "rc" && parts[2] == s.name {
				n++
			}
		}
		if n == 0 {
			t.Errorf("no range case over %s is accepted", s.name)
		}
	}
	t.Logf("%d cases: %d rejected, %d excluded, %d run", len(cases), len(rejected), len(rcExcluded), len(run))
	dir := t.TempDir()
	writeAliasPkg(t, dir, run)
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 1, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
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
