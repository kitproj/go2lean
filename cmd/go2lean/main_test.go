package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestRun(t *testing.T) {
	for _, tc := range []struct {
		args []string
		code int
	}{
		{nil, 2},
		{[]string{"version"}, 0},
		{[]string{"help"}, 0},
		{[]string{"gen"}, 2},
		{[]string{"needs"}, 2},
		{[]string{"check", "-lean", "x", "does-not-exist"}, 1},
		{[]string{"nope"}, 2},
	} {
		var out, errOut bytes.Buffer
		if got := run(tc.args, &out, &errOut); got != tc.code {
			t.Errorf("run(%q) = %d, want %d (stderr %q)", tc.args, got, tc.code, errOut.String())
		}
	}
}

func TestInitProject(t *testing.T) {
	dir := t.TempDir()
	var out bytes.Buffer
	if code := run([]string{"init", "-lean", dir, "-root", "Proofs"}, &out, &out); code != 0 {
		t.Fatalf("init: %d\n%s", code, out.String())
	}
	lake, err := os.ReadFile(filepath.Join(dir, "lakefile.toml"))
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{`name = "Proofs"`, `subDir = "lean"`, `git = "https://github.com/kitproj/go2lean"`, `rev = "main"`} {
		if !strings.Contains(string(lake), s) {
			t.Errorf("lakefile.toml has no %q:\n%s", s, lake)
		}
	}
	for _, f := range []string{"lean-toolchain", "Proofs.lean", "scripts/CheckAxioms.lean"} {
		if _, err := os.Stat(filepath.Join(dir, f)); err != nil {
			t.Error(err)
		}
	}
	// A second init does not change the files.
	out.Reset()
	run([]string{"init", "-lean", dir, "-root", "Proofs"}, &out, &out)
	if !strings.Contains(out.String(), "not changed") {
		t.Errorf("second init: %s", out.String())
	}
}

// The embedded copies must be the same as the files in lean/.
func TestAssetsUpToDate(t *testing.T) {
	for asset, src := range map[string]string{
		"assets/CheckAxioms.lean": "../../lean/scripts/CheckAxioms.lean",
		"assets/lean-toolchain":   "../../lean/lean-toolchain",
	} {
		a, err1 := os.ReadFile(asset)
		b, err2 := os.ReadFile(src)
		if err1 != nil || err2 != nil || string(a) != string(b) {
			t.Errorf("%s is not the same as %s; copy it", asset, src)
		}
	}
}

func TestLibraryRev(t *testing.T) {
	defer func(v string) { version = v }(version)
	for v, want := range map[string]string{"dev": "main", "v0.1.0": "v0.1.0"} {
		version = v
		if got := libraryRev(); got != want {
			t.Errorf("version %s: libraryRev() = %s, want %s", v, got, want)
		}
	}
}
