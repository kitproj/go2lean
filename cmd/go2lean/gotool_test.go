package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestGoTool uses go2lean as a tool of another Go module, as docs/tutorial.md
// tells: `go tool go2lean init`, `go tool go2lean check ./...`, and
// `go generate` with a //go:generate directive. The module requires this
// copy of go2lean with a replace directive, and its Lean project requires
// this copy of the Go2Lean library.
func TestGoTool(t *testing.T) {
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
	write := func(name, content string) {
		t.Helper()
		if err := writeFile(filepath.Join(mod, name), content); err != nil {
			t.Fatal(err)
		}
	}
	goVersion := regexp.MustCompile(`(?m)^go \S+`).FindString(readFile(t, filepath.Join(repo, "go.mod")))
	write("go.mod", "module example.com/user\n\n"+goVersion+"\n\n"+
		"tool github.com/kitproj/go2lean/cmd/go2lean\n\n"+
		"require github.com/kitproj/go2lean v0.0.0\n\n"+
		"replace github.com/kitproj/go2lean => "+repo+"\n")
	// A package with the //go:generate directive.
	write("mathx/mathx.go", `// Package mathx has a verified function.
package mathx

//go:generate go tool go2lean gen .

// Clamp returns x, limited to the range lo to hi.
//
//lean:requires lo <= hi
//lean:ensures  lo <= result && result <= hi
func Clamp(x, lo, hi int) int {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}
`)
	// A package without the directive.
	write("absx/absx.go", `// Package absx has a verified function.
package absx

// Abs returns the absolute value of x.
//
//lean:requires x > -9223372036854775808
//lean:ensures  result >= 0
func Abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}
`)
	// A package with no contracts: check ./... does not translate it.
	write("plain/plain.go", "package plain\n\nfunc F(m map[string]int) int { return len(m) }\n")

	goCmd := func(dir string, args ...string) (string, error) {
		t.Helper()
		cmd := exec.Command("go", args...)
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "GOFLAGS=-mod=mod")
		out, err := cmd.CombinedOutput()
		return string(out), err
	}

	if out, err := goCmd(mod, "tool", "go2lean", "init"); err != nil {
		t.Fatalf("go tool go2lean init: %v\n%s", err, out)
	}
	// Use this copy of the library in place of the one on GitHub.
	lakefile := filepath.Join(mod, "lean", "lakefile.toml")
	lf := readFile(t, lakefile)
	lf = regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(lf, `path = "`+filepath.Join(repo, "lean")+`"`)
	write("lean/lakefile.toml", lf)

	// go generate, in the package directory, finds the module's lean directory.
	if out, err := goCmd(filepath.Join(mod, "mathx"), "generate", "."); err != nil {
		t.Fatalf("go generate: %v\n%s", err, out)
	}
	if _, err := os.Stat(filepath.Join(mod, "lean", "Verify", "Gen", "Mathx.lean")); err != nil {
		t.Fatalf("go generate did not write the model: %v", err)
	}

	out, err := goCmd(mod, "tool", "go2lean", "check", "./...")
	if err != nil {
		t.Fatalf("go tool go2lean check ./...: %v\n%s", err, out)
	}
	for _, want := range []string{"Absx.lean", "Mathx.lean", "0 with sorry"} {
		if !strings.Contains(out, want) {
			t.Errorf("check output has no %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "Plain") {
		t.Errorf("check translated the package without contracts:\n%s", out)
	}

	// A wrong contract: check fails with a nonzero status and names the function.
	src := readFile(t, filepath.Join(mod, "absx", "absx.go"))
	write("absx/absx.go", strings.Replace(src, "result >= 0", "result > 0", 1))
	out, err = goCmd(mod, "tool", "go2lean", "check", "./...")
	if err == nil {
		t.Fatalf("check passed with a wrong contract:\n%s", out)
	}
	if !strings.Contains(out, "Abs: the proof of its contract failed") {
		t.Errorf("check output does not name Abs:\n%s", out)
	}
}

func readFile(t *testing.T, path string) string {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}
