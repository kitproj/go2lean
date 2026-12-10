package main

import (
	"bytes"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func TestSplitTarget(t *testing.T) {
	t.Chdir("testdata/refute")
	for _, tc := range []struct{ in, dir, name, err string }{
		{"./ranges.Mid", "./ranges", "Mid", ""},
		{"ranges.Span.Len", "ranges", "Span.Len", ""},
		{"../refute/argo.ParseStringToDuration", "../refute/argo", "ParseStringToDuration", ""},
		{"./ranges", "", "", "write the package directory and the function"},
		{"./ranges.", "", "", "write the package directory and the function"},
		{"./nodir.F", "", "", "./nodir is not a directory"},
	} {
		dir, name, err := splitTarget(tc.in)
		if tc.err != "" {
			if err == nil || !strings.Contains(err.Error(), tc.err) {
				t.Errorf("splitTarget(%q): error %v, want %q", tc.in, err, tc.err)
			}
			continue
		}
		if err != nil || dir != tc.dir || name != tc.name {
			t.Errorf("splitTarget(%q) = %q, %q, %v", tc.in, dir, name, err)
		}
	}
	// The name of the package in the current directory.
	t.Chdir("ranges")
	if dir, name, err := splitTarget("ranges.Mid"); err != nil || dir != "." || name != "Mid" {
		t.Errorf("splitTarget(ranges.Mid) in ranges = %q, %q, %v", dir, name, err)
	}
}

// TestRefute runs go2lean refute (issue #115) on the module in
// testdata/refute: contracts that are false for some inputs (ranges), and a
// copy of ParseStringToDuration of argo-workflows, whose contract the
// Argo study refuted by hand.
func TestRefute(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "refute"), mod); err != nil {
		t.Fatal(err)
	}
	t.Chdir(mod)
	go2lean := func(args ...string) (string, int) {
		t.Helper()
		var out bytes.Buffer
		code := run(args, &out, &out)
		return out.String(), code
	}
	if out, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s", out)
	}
	// Use this copy of the library in place of the one on GitHub.
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}

	for _, tc := range []struct {
		name string
		args []string
		code int
		want []string
	}{
		{"refuted", []string{"./ranges.Mid", "9223372036854775807", "9223372036854775807"}, 0, []string{
			"Mid(9223372036854775807, 9223372036854775807)\n  Lean: -1\n  Go:   -1\n",
			"The contract of Mid is false for this input: Lean proved Mid.refuted : ¬ Mid.spec, by decide.",
		}},
		{"not a counterexample", []string{"./ranges.Mid", "1", "3"}, 1, []string{
			"Lean: 2\n  Go:   2\n", "The contract of Mid holds for this input: it is not a counterexample.",
		}},
		{"requires", []string{"./ranges.Mid", "3", "1"}, 1, []string{
			"The input does not meet the requires lines of Mid: it is not a counterexample.",
		}},
		{"panic", []string{"./ranges.Name", "Level(7)"}, 0, []string{
			"Lean: panic: index out of range\n",
			"Go:   panic: runtime error: index out of range [7] with length 3\n",
			"Lean proved Name.refuted : ¬ Name.spec, by decide.",
		}},
		{"may_panic", []string{"./ranges.Last", "[]int{}"}, 1, []string{
			"The model panics, and the contract permits it (//lean:may_panic): the input is not a counterexample.",
		}},
		{"may_panic, refuted", []string{"./ranges.Last", "[]int{1, -4}"}, 0, []string{
			"Lean proved Last.refuted : ¬ Last.spec, by decide.",
		}},
		{"method and struct", []string{"./ranges.Span.Len", `Span{Lo: 5, Hi: 2, Name: "x"}`}, 0, []string{
			`Span.Len({5 2 "x"})`, "Lean: -3\n", "Lean proved Span.Len.refuted : ¬ Span.Len.spec, by decide.",
		}},
		{"map and variadic", []string{"./ranges.Total", `map[string]int{"a": -1}`, `"a"`, `"b"`}, 0, []string{
			`Total(map["a":-1], ["a" "b"])`, "Lean: -1\n",
			// The kernel cannot run the loop, so decide fails.
			"by native_decide (it trusts the Lean compiler).",
		}},
		{"bad literal", []string{"./ranges.Mid", "1", "x"}, 1, []string{"go2lean refute: x: undefined: x"}},
		{"bad type", []string{"./ranges.Name", "-1"}, 1, []string{"go2lean refute: -1: -1 overflows uint8"}},
		{"string without quotes", []string{"./argo.ParseStringToDuration", "10"}, 1, []string{
			"10 has type untyped int, not string (a string literal has quotes",
		}},
		{"arguments", []string{"./ranges.Mid", "1"}, 1, []string{"Mid takes 2 arguments (int, int), and the command has 1"}},
		{"no function", []string{"./ranges.Nope"}, 1, []string{"package ranges has no function Nope", "Span.Len"}},
		{"argo", []string{"./argo.ParseStringToDuration", `"9223372037"`}, 0, []string{
			"Lean: (-9223372036709551616, <nil>)\n  Go:   (-9223372036709551616, <nil>)\n",
			"Lean proved ParseStringToDuration.refuted : ¬ ParseStringToDuration.spec, by decide.",
		}},
		{"argo, 10 s", []string{"./argo.ParseStringToDuration", `"10"`}, 1, []string{"(10000000000, <nil>)", "it is not a counterexample"}},
		{"argo, requires", []string{"./argo.ParseStringToDuration", `"1h"`}, 1, []string{"does not meet the requires lines"}},
	} {
		out, code := go2lean(append([]string{"refute"}, tc.args...)...)
		if code != tc.code {
			t.Errorf("%s: refute %v = %d, want %d:\n%s", tc.name, tc.args, code, tc.code, out)
			continue
		}
		for _, w := range tc.want {
			if !strings.Contains(out, w) {
				t.Errorf("%s: refute %v: no %q in:\n%s", tc.name, tc.args, w, out)
			}
		}
	}

	// -keep writes the theorem next to the Go code; Lean checks it.
	out, code := go2lean("refute", "-keep", "./argo.ParseStringToDuration", `"9223372037"`)
	if code != 0 || !strings.Contains(out, "Wrote argo/argo_refute.lean; check it with lake env lean argo/argo_refute.lean") {
		t.Fatalf("refute -keep = %d:\n%s", code, out)
	}
	thm := readFile(t, "argo/argo_refute.lean")
	for _, w := range []string{
		"go2lean refute: the contract of ParseStringToDuration is false for ParseStringToDuration(\"9223372037\").",
		"\nimport argo.argo_gen\n", "\nnamespace argo\n",
		"theorem ParseStringToDuration.refuted : ¬ ParseStringToDuration.spec := fun h =>\n  GoM.not_triple (h (GoString.ofList [57, 50, 50, 51, 51, 55, 50, 48, 51, 55])) (by decide) (by decide)\n",
	} {
		if !strings.Contains(thm, w) {
			t.Errorf("argo_refute.lean has no %q:\n%s", w, thm)
		}
	}
	cmd := exec.Command("lake", "env", "lean", "argo/argo_refute.lean")
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("lake env lean argo/argo_refute.lean: %v\n%s", err, b)
	}
}
