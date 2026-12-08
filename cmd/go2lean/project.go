package main

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime/debug"
	"strings"
)

// findLeanDir gives the Lean project directory when -lean is not set: the
// first "lean" directory with a lakefile.toml in the current directory or a
// parent directory, up to the root of the Go module. So `go generate` in a
// package directory finds the project of its module. If there is none, it
// gives "lean".
func findLeanDir() string {
	dir, err := os.Getwd()
	if err != nil {
		return "lean"
	}
	for {
		lean := filepath.Join(dir, "lean")
		if _, err := os.Stat(filepath.Join(lean, "lakefile.toml")); err == nil {
			if rel, err := filepath.Rel(mustGetwd(), lean); err == nil {
				return rel
			}
			return lean
		}
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return "lean"
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "lean"
		}
		dir = parent
	}
}

func mustGetwd() string {
	wd, _ := os.Getwd()
	return wd
}

var defaultTargets = regexp.MustCompile(`(?m)^defaultTargets\s*=\s*\[\s*"([^"]+)"\s*\]`)

// findRoot gives the Lean library for the generated files when -root is not
// set: the one default target of the lakefile.toml that `go2lean init`
// wrote. If there is no such file, it gives "Verify".
func findRoot(leanDir string) string {
	b, err := os.ReadFile(filepath.Join(leanDir, "lakefile.toml"))
	if err != nil {
		return "Verify"
	}
	if m := defaultTargets.FindSubmatch(b); m != nil {
		return string(m[1])
	}
	return "Verify"
}

// packageDirs gives the package directories of the arguments. A directory
// is used as it is. A pattern with "..." (such as ./...) is expanded with
// `go list`, and only the packages that have a //lean: comment are kept,
// because go2lean translates only the packages that you verify.
func packageDirs(args []string) ([]string, error) {
	return listPackageDirs(args, false)
}

// listPackageDirs is packageDirs. If all is true, it keeps the packages that
// have no //lean: comment too.
func listPackageDirs(args []string, all bool) ([]string, error) {
	var out []string
	for _, a := range args {
		if !strings.Contains(a, "...") {
			out = append(out, a)
			continue
		}
		var stderr bytes.Buffer
		// A directory with only test files is not a package to translate.
		cmd := exec.Command("go", "list", "-f", "{{if .GoFiles}}{{.Dir}}{{end}}", a)
		cmd.Stderr = &stderr
		b, err := cmd.Output()
		if err != nil {
			return nil, fmt.Errorf("go list %s: %v\n%s", a, err, stderr.String())
		}
		wd := mustGetwd()
		for _, dir := range strings.Fields(string(b)) {
			ok, err := hasDirectives(dir)
			if err != nil {
				return nil, err
			}
			if !ok && !all {
				continue
			}
			if rel, err := filepath.Rel(wd, dir); err == nil && !strings.HasPrefix(rel, "..") {
				dir = "./" + filepath.ToSlash(rel)
			}
			out = append(out, dir)
		}
	}
	if len(out) == 0 && all {
		return nil, errors.New("no packages")
	}
	if len(out) == 0 {
		return nil, errors.New("no packages with //lean: comments")
	}
	return out, nil
}

// hasDirectives tells if a Go file of the package (not a test) has a
// //lean: comment.
func hasDirectives(dir string) (bool, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return false, err
	}
	for _, e := range entries {
		n := e.Name()
		if e.IsDir() || !strings.HasSuffix(n, ".go") || strings.HasSuffix(n, "_test.go") {
			continue
		}
		b, err := os.ReadFile(filepath.Join(dir, n))
		if err != nil {
			return false, err
		}
		if bytes.Contains(b, []byte("//lean:")) {
			return true, nil
		}
	}
	return false, nil
}

// buildVersion gives the version of this binary: the version that the
// release build sets, or else the module version that `go install` and
// `go get -tool` record (such as v0.1.1), or else "dev".
func buildVersion() string {
	if version != "dev" {
		return version
	}
	if bi, ok := debug.ReadBuildInfo(); ok && strings.HasPrefix(bi.Main.Version, "v") {
		return bi.Main.Version
	}
	return "dev"
}
