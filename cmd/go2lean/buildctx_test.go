package main

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// TestPackageDirsCgo checks that a pattern finds a package whose //lean:
// comments are only in a file for cgo off, also with cgo on: gen then gives the
// error, and does not leave the package out (issue #858).
func TestPackageDirsCgo(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "with space")
	for f, s := range map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"a/on.go":  "//go:build cgo\n\npackage p\n",
		"a/off.go": "//go:build !cgo\n\npackage p\n\n//lean:ensures true\nfunc F() {}\n",
	} {
		f = filepath.Join(dir, f)
		if err := os.MkdirAll(filepath.Dir(f), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(f, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("CGO_ENABLED", "1")
	t.Chdir(dir)
	got, err := packageDirs([]string{"./..."})
	if err != nil {
		t.Fatal(err)
	}
	if want := []string{"./a"}; !slices.Equal(got, want) {
		t.Errorf("packageDirs = %q, want %q", got, want)
	}
}
