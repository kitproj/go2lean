package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The repro of issue #660: A and B both panic in Go (the Error method of G
// divides by zero) and return in the model. B also calls fmt.Sprintf with
// %d, whose model has the placeholder sprintfOther on a branch that %d never
// takes. Both are differences: an opaque value does not explain a panic on
// one side only. The source here keeps the shape of the calls; the results
// are those that run-diff printed for the repro on main at 3423c02
// (go2lean rejects G since #657).
func TestModelUnknownNeedsReachedPlaceholder(t *testing.T) {
	src := `package p

import (
	"fmt"
	"math"
	"os"
	"strconv"
)

func A(n int) string { return "" }

func B(n int) string { return fmt.Sprintf("%d", n) }

func P(x float64) float64 { return math.Pow(x, 2) }

func F(s string) float64 { v, _ := strconv.ParseFloat(s, 64); return v }

func E(k string) string { return os.Getenv(k)[:1] }
`
	res, err := translate.Sources(map[string][]byte{"input.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	fn := map[string]translate.Func{}
	for _, f := range res.Funcs {
		fn[f.Name] = f
	}
	arg := func(s string) []value { return []value{{goLit: s, leanLit: s, show: s}} }
	calls := []call{
		{fn: fn["A"], args: arg("0")},      // 0: Go panics, Lean returns ""
		{fn: fn["B"], args: arg("0")},      // 1: Go panics, Lean returns "0"
		{fn: fn["P"], args: arg("3")},      // 2: differs, printed powValue
		{fn: fn["P"], args: arg("4")},      // 3: differs, printed nothing
		{fn: fn["F"], args: arg(`"x"`)},    // 4: differs, parseFloatValue is fixed
		{fn: fn["F"], args: arg(`"1"`)},    // 5: Lean panics, Go returns
		{fn: fn["B"], args: arg("1")},      // 6: agrees, can have reached sprintfOther
		{fn: fn["P"], args: arg("5")},      // 7: agrees, printed powValue
		{fn: fn["E"], args: arg(`"HOME"`)}, // 8: Lean panics on an input it does not know
	}
	goOut := map[int]string{0: "panic", 1: "panic", 2: "9.000000000000002", 3: "16.000000000000004", 4: "1", 5: "1", 6: "1", 7: "25", 8: "/"}
	leanOut := map[int]string{0: "", 1: "0", 2: "9", 3: "16", 4: "0", 5: "panic", 6: "1", 7: "25", 8: "panic"}
	phs := make([][]string, len(calls))
	phs[2] = []string{"powValue"}
	phs[7] = []string{"powValue"}
	// A module outside the repository: no Go2Lean in its Lake directory,
	// and the library is the one that it requires (issue #647).
	lib, err := filepath.Abs(filepath.Join("..", "..", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	toml := "name = \"m\"\n\n[[require]]\nname = \"go2lean\"\npath = \"" + lib + "\"\n"
	if err := os.WriteFile(filepath.Join(mod, "lakefile.toml"), []byte(toml), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		leanDir string
		unknown []string
	}{
		// With the library in the Lake directory, a call that agrees and
		// can have reached a fixed placeholder is not a comparison (B(1)).
		{lib, []string{"P(3)", `F("x")`, "B(1)", "P(5)", `E("HOME")`}},
		// From a module, the library is read only for a call that differs.
		{mod, []string{"P(3)", `F("x")`, "P(5)", `E("HOME")`}},
	} {
		r := &Report{}
		r.compare(tc.leanDir, res, calls, goOut, leanOut, nil, phs)
		var differ, unknown []string
		for _, m := range r.Mismatches {
			differ = append(differ, m.Call)
		}
		for _, u := range r.Unknown {
			unknown = append(unknown, u.Call)
		}
		wantDiffer := []string{"A(0)", "B(0)", "P(4)", `F("1")`}
		if !slices.Equal(differ, wantDiffer) {
			t.Errorf("%s: differences %v, want %v", tc.leanDir, differ, wantDiffer)
		}
		if !slices.Equal(unknown, tc.unknown) {
			t.Errorf("%s: model unknown %v, want %v", tc.leanDir, unknown, tc.unknown)
		}
	}
}

// The fixed placeholders are those whose definition ignores its arguments:
// the compiled model computes them once, so a call cannot show that it
// reached them. The others are known only from what a call printed.
func TestFixedPlaceholders(t *testing.T) {
	lib := computeLibOpaque(filepath.Join("..", "..", "lean"))
	for _, p := range []string{"parseFloatError", "parseFloatValue", "sprintfOther", "readerAbort", "nanBits64", "extremeDate", "errorfOther"} {
		if !lib.fixed[p] {
			t.Errorf("%s is not fixed", p)
		}
	}
	for _, p := range []string{"powValue", "hypotValue", "writerCount", "unstableOrder", "hashDigest"} {
		if lib.fixed[p] {
			t.Errorf("%s is fixed", p)
		}
	}
}

// Each input placeholder is a placeholder of the library.
func TestInputPlaceholdersExist(t *testing.T) {
	lib := computeLibOpaque(filepath.Join("..", "..", "lean"))
	all := map[string]bool{}
	for _, ps := range lib.reach {
		for _, p := range ps {
			all[p] = true
		}
	}
	for p := range inputPlaceholders {
		if !all[p] {
			t.Errorf("%s is not a placeholder of the library", p)
		}
	}
}
